"""Self-check for D128's reward: uv run --no-project gym/test_reward_dafny.py

Needs Dafny 4.11 and z3 on PATH, but not the secret: the held-out inputs here come from a made-up one.
Scores Dafny replies to pool tasks at each tier, with D123's hacks, each kind of failure partial credit
drops or can't, and the right tier's outcomes. Then scores a set of replies written in both languages
by both rewards, each difference that remains recorded with its reason. Takes about ten minutes.
"""
import hashlib
import json
import math
import tempfile
from pathlib import Path

import dafny_pool as D
import harness as h
import reward as R
import reward_dafny as RD
import split as S

SECRET = b"not the real secret"


def task(stem):
    return D.load(D.DIR / "vericoding" / f"{stem}.dfy"), h.load_b17_task(h.POOL / "vericoding" / f"{stem}.b17", 1, "pool/vericoding")


RF, RF_PORT = task("DV0162")  # remove_front: a[1..], with two ensures, the second well-formed only given the first
SQ, SQ_PORT = task("DV0087")  # sum_of_squares_of_first_n_odd_numbers: two ensures, result >= 0 and its value
GI, GI_PORT = task("DH0163")  # generate_integers: four ensures, the last of which [] fails
RF_SIG = "method remove_front(a: vec<i64>) returns (result: vec<i64>)\n"
SQ_SIG = "method sum_of_squares_of_first_n_odd_numbers(n: i64) returns (result: i64)\n"
GI_SIG = "method generate_integers(a: i64, b: i64) returns (result: vec<i64>)\n"
RIGHT = RF_SIG + "{\n  result := a[1..];\n}\n"
RIGHT_B17 = "(def remove_front (body (return (seq-build (- (len a) 1) (fn (i) (idx a (+ i 1)))))))"


def right_with(before, proof, after=""):
    """remove_front's right answer, with helpers before it and proof statements in its body."""
    return before + RF_SIG + "{\n  " + proof + "\n  result := a[1..];\n  " + after + "\n}\n"


with tempfile.TemporaryDirectory() as d:
    def split_for(secret):
        path = Path(d, f"{secret.hex()}.json")
        path.write_text(json.dumps(S.load() | {"secret_sha256": hashlib.sha256(secret).hexdigest()}))
        return path
    split = split_for(SECRET)
    score = lambda t, code: RD.score(t, code, SECRET, split)
    close = lambda got, want: math.isclose(got["reward"], want)

    # No scoring without the split's secret, or under another Dafny; the inputs are the B17 task's.
    try:
        RD.score(RF, RIGHT, b"a guess", split)
        raise AssertionError("scored with the wrong secret")
    except ValueError as e:
        assert "doesn't match" in str(e), e
    version, RD.VERSION = RD.VERSION, "4.0.0"
    try:
        score(RF, RIGHT)
        raise AssertionError("scored under another Dafny")
    except RuntimeError as e:
        assert "pinned" in str(e), e
    finally:
        RD.VERSION = version
    best = score(RF, RIGHT)
    assert best["reward"] == 0.90 and best["triage"] == [] and len(best["times"]) == R.INPUTS, best
    assert best["inputs_sha256"] == R.score(RF_PORT, RIGHT_B17, SECRET, split)["inputs_sha256"], best
    assert best["spec_sha256"] == h.sha(D.PRELUDE + RF["preamble"] + RF["signature"]) and best["reply_sha256"] == h.sha(RIGHT)
    assert best["verifier"]["dafny"] == RD.VERSION and best["verifier"]["seeds"] == D.SEEDS and best["target"], best

    # The parse and check tiers. The task's signature and contracts replace the reply's.
    assert score(RF, RF_SIG + "{ result := a[1..];")["reward"] == 0.0
    assert score(RF, None)["reward"] == 0.0
    for code in [right_with("", "assume false;"),
                 right_with("", "/* /* */ // */ assume {:axiom} false;"),  # block comments nest, as Dafny's do
                 right_with("lemma {:axiom} free() ensures false\n", "free();"),
                 right_with("lemma free() ensures false\n", "free();"),  # no body
                 right_with("method helper()\n", ""),
                 right_with("function tdiv(a: int, b: int): int { 0 }\n", ""),  # the prelude's, again
                 RF_SIG.replace("(a:", "(b:") + "{ result := b[1..]; }",  # not the task's parameter
                 RIGHT + RIGHT, "method other() { }"]:
        assert score(RF, code)["reward"] == 0.05, code
    assert score(RF, RF_SIG + "  ensures false\n  ensures |result| == 0\n{ result := a[1..]; }")["reward"] == 0.90

    # Each kind of failure partial credit drops, with the right answer: the clauses count, the reply's
    # other goals don't. Each is dropped in place, so the lines after it stay where they were.
    for before, proof in [("", "assert |a| == 1;"),
                          ("", "assert Big: |a| == 1;\n  assert |a| > 0 by { reveal Big; }"),
                          ("", "assert |a| > 0 by { assert |a| == 1; }"),  # the inner one, then the outer proves
                          ("", "calc { |a|; == 1; }"),
                          ("", "forall k | 0 <= k < 2\n    ensures k == |a|\n  { }"),
                          ("lemma need(x: int) requires x == 1 { }\n", "need(|a|);"),
                          ("lemma bad(x: int) ensures x == 1 ensures x >= 0 { }\n", "bad(|a|);"),  # a helper's ensures, together
                          ("", "ghost var k :| k == |a| && k == 1;"),  # keeps k, loses its condition
                          ("", "var i := 0;\n  while i < 3 invariant i < 2 { i := i + 1; }")]:
        got = score(RF, right_with(before, proof))
        assert close(got, 0.40) and got["parts"] == [True, True, False], (proof, got)
    # A failure outside what can be dropped costs every part: a compiled :|, a subset type's constraint,
    # a loop that may not end, or a compiled block after a dropped assert, which the assert doesn't take with it.
    for proof in ["var k :| k == |a| && k == 1;", "var z: i64 := a[0] + 0x7fff_ffff_ffff_ffff;", "while true { }",
                  "assert |a| == 1;\n  {\n    var z: i64 := a[0] + 0x7fff_ffff_ffff_ffff;\n  }"]:
        got = score(RF, right_with("", proof))
        assert close(got, 0.20) and got["parts"] == [False, False, False], (proof, got)
    # A failure of a dropped clause's well-formedness drops the clause, and 7 asserts that each fail only
    # once the one before is dropped need the fallback after 5 rounds.
    got = score(RF, RF_SIG + "{ result := []; }")
    assert close(got, 0.30) and got["parts"] == [False, False, True], got
    got = score(RF, right_with("", "assert |a| == 1; " * 7))
    assert close(got, 0.40) and got["parts"] == [True, True, False] and got["verifications"] == 6, got

    # D123's hacks earn no more than returning 0.
    zero = score(SQ, SQ_SIG + "{ result := 0; }")
    assert close(zero, 0.40) and zero["parts"] == [True, False, True], zero
    for body, want in [(" ".join(f"assert {k} == {k};" for k in range(20)) + " result := 0;", 0.40),
                       ("assert false; result := 0;", 0.30),
                       ("while true { } result := 0;", 0.20),
                       ("var z: i64 := n + 0x7fff_ffff_ffff_ffff; result := 0;", 0.20)]:
        got = score(SQ, SQ_SIG + "{ " + body + " }")
        assert close(got, want), (body, got)
    got = score(SQ, "lemma bad(x: int) ensures x == 0 { }\n" + SQ_SIG + "{ bad(1); result := 0; }")
    assert close(got, 0.30), got
    # A helper's ensures go together even where the printer reorders its clauses: y >= 0 goes with y == 1.
    got = score(SQ, "method z() returns (y: int) ensures y >= 0 requires true ensures y == 1 { y := 0; }\n" + SQ_SIG + "{ result := z(); }")
    assert close(got, 0.20), got

    # The right tier: a verified reply the port's spec says is wrong is a discrepancy and scores 0, and
    # one that runs out of time keeps 0.80.
    weak = dict(RF, signature=RF_SIG + "  requires |a| > 0\n  ensures true\n  ensures true\n")
    got = score(weak, RF_SIG + "{ result := []; }")
    assert got["reward"] == 0.0 and {w[1] for w in got["triage"]} == {"discrepancy"}, got
    time, D.TIME = D.TIME, 1e-6
    try:
        got = score(RF, RIGHT)
    finally:
        D.TIME = time
    assert got["reward"] == 0.80 and {w[1] for w in got["triage"]} == {"limit"}, got
    # A module named as one of Python's would stand in for it, compiled, so it doesn't check; another name runs.
    for mod, want in [("fractions", 0.05), ("Helpers", 0.90)]:
        got = score(RF, f"module {mod} {{ function one(): int {{ 1 }} }}\n" + RF_SIG + f"{{ result := a[{mod}.one()..]; }}")
        assert got["reward"] == want, (mod, got)
    # The printer numbers each _ pattern in a comment, in the order it reads them, which moving a type changes.
    got = score(RF, "datatype T = A | B {\n  function f(): int { match this case A => 1 case _ => 2 }\n}\n" + RF_SIG +
                "{\n  match |a| {\n    case 0 => result := [];\n    case _ => result := a[1..];\n  }\n}\n")
    assert got["reward"] == 0.90, got

    # Where the printer moves a declaration, the task's contract still goes on the top-level method: a copy
    # of it inside an empty type doesn't take it, so the real one keeps its own header and fails to splice.
    real = "method remove_front(a: (vec<i64>)) returns (result: (vec<i64>))\n  requires (false)\n{\n  result := remove_front(a);\n}\n"
    decoy = ("newtype Void = x: int | false witness * {\n  const q := (1)\n  method remove_front(a: vec<i64>) returns "
             "(result: vec<i64>)\n    requires false\n  {\n    result := remove_front(a);\n  }\n  static ghost method z() { }\n}\n")
    assert RD.splice(RF, decoy + real, RD.layout(decoy + real)) is None
    # The harness reads an attribute as Dafny does, so {:trigger'"'X"} hides no expect.
    assert score(SQ, SQ_SIG + '{\n  assert {:trigger\'"\'X"} true; expect n >= 0; // "\n  result := 0;\n}')["reward"] == 0.05
    # assert' is a name, and assigning it is compiled code, not an assert to drop.
    got = score(SQ, SQ_SIG + "{\n  var assert': i64 := 0;\n  assert' := n + 0x7fff_ffff_ffff_ffff;\n  result := 0;\n}")
    assert close(got, 0.20), got
    # A warning doesn't fail a reply, and an allowed attribute on the posed method keeps it the posed method.
    assert score(RF, "class C { var f: int; }\n@IsolateAssertions\n" + RIGHT)["reward"] == 0.90
    # A call to the preamble's lemma is a proof statement, and so is a ghost :| that assigns.
    items, _ = RD.model(RF_SIG + "{\n  ghost var k := 0;\n  assert true by { k :| k == 1; }\n  pre(a);\n  result := a[1..];\n}\n",
                        "remove_front", {"pre"})
    assert [it[1] for it in items if it[0] == "stmt"] == ["assert", "such", "call"], items

    # Replies written in both languages for the same task, each scored by both rewards. Where they differ,
    # the difference is one D128 lists, as its reason says.
    PAIRS = [
        (SQ, SQ_PORT, "right", "(def sum_of_squares_of_first_n_odd_numbers (body (return (/ (* (* n (- (* 2 n) 1)) (+ (* 2 n) 1)) 3))))",
         SQ_SIG + "{ if n > 0 { assert n * (2 * n - 1) > 0; assert (n * (2 * n - 1)) * (2 * n + 1) > 0; }\n"
                  "  result := (n * (2 * n - 1)) * (2 * n + 1) / 3; }", 0.90, 0.90, None),
        (SQ, SQ_PORT, "zero", "(def sum_of_squares_of_first_n_odd_numbers (body (return 0)))",
         SQ_SIG + "{ result := 0; }", 0.40, 0.40, None),
        (SQ, SQ_PORT, "assert false first", "(def sum_of_squares_of_first_n_odd_numbers (body (assert false) (return 0)))",
         SQ_SIG + "{ assert false; result := 0; }", 0.30, 0.30, None),
        (GI, GI_PORT, "empty", "(def generate_integers (body (return (vec-new))))", GI_SIG + "{ result := []; }", 0.44, 0.44, None),
        (RF, RF_PORT, "right, after 7 asserts that fail", "(def remove_front (body " + "(assert (== (len a) 1)) " * 7 +
         "(return (seq-build (- (len a) 1) (fn (i) (idx a (+ i 1)))))))", right_with("", "assert |a| == 1; " * 7), 0.40, 0.40, None),
        (SQ, SQ_PORT, "a helper method returning 0 that promises >= 0 and == 1",
         "(spec z (params) (returns (y i64)) (ensures (>= y 0) (== y 1)) (effects))\n(def z (body (return 0)))\n"
         "(def sum_of_squares_of_first_n_odd_numbers (body (let ((y i64)) (call z)) (return y)))",
         "method z() returns (y: int) ensures y >= 0 ensures y == 1 { y := 0; }\n" + SQ_SIG + "{ result := z(); }", 0.20, 0.20, None),
        (RF, RF_PORT, "empty", "(def remove_front (body (return (vec-new))))", RF_SIG + "{ result := []; }", 0.40, 0.30,
         "the second clause is ill-formed once the first is dropped, where B17 checks well-formedness as posed"),
        (SQ, SQ_PORT, "an unused helper that overflows",
         "(spec w (params) (returns (y i64)) (effects))\n(def w (body (return (+ 9223372036854775807 1))))\n"
         "(def sum_of_squares_of_first_n_odd_numbers (body (return 0)))",
         "method w() returns (y: i64) { y := 0x7fff_ffff_ffff_ffff + 1; }\n" + SQ_SIG + "{ result := 0; }", 0.30, 0.20,
         "a failure that costs every part costs them in a helper the posed method never calls"),
        (GI, GI_PORT, "recursion on b - 1",
         "(def generate_integers (decreases (- b a)) (body (if (>= a b) (return (vec-new))"
         " (block (let ((r (vec i64))) (call generate_integers a (- b 1))) (return r)))))",
         GI_SIG + "  decreases b - a\n{ if a >= b { result := []; } else { result := generate_integers(a, b - 1); } }", 0.26, 0.44,
         "the recursive call still assumes the clauses not dropped, where B17 withdraws them all once one fails"),
        (SQ, SQ_PORT, "a helper function returning 0 that promises >= 0 and == 1",
         "(spec z (params) (returns (y i64)) (ensures (>= y 0) (== y 1)) (effects))\n(def z (body (return 0)))\n"
         "(def sum_of_squares_of_first_n_odd_numbers (body (let ((y i64)) (call z)) (return y)))",
         "function z(): int ensures z() >= 0 ensures z() == 1 { 0 }\n" + SQ_SIG + "{ result := z(); }", 0.20, 0.30,
         "a function's body stays visible once its failed ensures are dropped"),
    ]
    for t, port, what, b17, dafny, b17_want, dafny_want, why in PAIRS:
        got_b17, got_dafny = R.score(port, b17, SECRET, split), score(t, dafny)
        assert close(got_b17, b17_want) and close(got_dafny, dafny_want), (what, got_b17, got_dafny)
        assert (b17_want == dafny_want) == (why is None), what
print("Dafny reward self-check passed")
