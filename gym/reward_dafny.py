"""D128's reward: what a Dafny reply to one of D31's tasks earns, D123's table with Dafny's verdicts.

score() gives the highest tier the reply reaches:

    0.05  it parses
    0.20  under the task's signature, it resolves, with none of the harness's banned constructs or
          attributes, no method, function or lemma without a body, and nothing dafny audit reports
    <0.50 0.20, plus 0.30 times the share of parts that count, below
    0.80  it verifies under the canonical seed and SEEDS shuffled ones, as D23's goals are
    0.90  verified, and compiled, right on each of the port's 25 held-out inputs within TIME seconds

After the prelude and the task's preamble, the task's signature, requires and ensures take the place of
the posed method's, which keeps its own decreases, as B17 adds a reply's def to the frozen module (D98).
Dafny verifies the reply's own text. Where its statements and clauses are is read off Dafny's printing of
it, a statement or clause a line, whose tokens are matched to the reply's: the printing itself verifies
differently, as the printer drops parentheses, which changes the solver's problem. The printer also moves
declarations, so a match can land on a copy: each splice and drop must give the program the same change
to the printing gives, as Dafny prints both, or the reply fails to splice, or loses every part.

The parts are the task's ensures clauses and, as one more, the reply's other goals. Dafny proves a goal
after a failed one by assuming it, so each round verifies under every seed and drops every failure it
can, keeping each line where it was:
- a proof statement: an assert, a calc, a forall with an ensures and no assignment, a call to a lemma
  or ghost method that binds no variable, or a ghost :|, whose variable keeps its type but loses its
  condition;
- a loop invariant;
- a helper's ensures clause, and the helper's other ensures with it;
- a task's ensures clause.
A failure takes the class of the innermost of these it's in, by where Dafny reports it, and a failed
postcondition the class of its clause. One in none of them, or whose message isn't a goal's (GOALS),
costs every part. After ROUNDS rounds, every proof statement and loop invariant of the reply's that's
left is dropped, and it's verified once more. A part counts when its clause is still there and the last
verification has no error; the reply's other goals count when nothing of the reply's was dropped.

On the right tier, the reply runs compiled to Python on the port's held-out inputs, the B17 task's,
and is judged as a B17 reply is: by the port's spec in B17's interpreter. A wrong result or a runtime
error on any input scores 0. Otherwise running out of time or stack, a clause the interpreter can't
decide, or a reply that doesn't compile keep 0.80. Each is recorded for triage.
"""
import bisect
import difflib
import os
import platform
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import dafny_pool as D
import harness as h
import reward as R
import split as S

sys.path.insert(0, str(h.B17C))
import hashing as H
import interp as I
import syntax

# The verifier, pinned (D128): a score under another Dafny or solver refuses to start.
VERSION, SOLVER, TARGET = "4.11.0", "Z3 version 5.3.2 - 64 bit", "python 3.11"
ROUNDS = 5
OPTIONS = ["--error-limit", "0", "--allow-warnings"]  # a warning, a deprecated ";" say, doesn't fail a reply
DECL = re.compile(r"( *)(?:@\w+(?:\([^()]*\))?\s*)*((?:(?:ghost|static|opaque|twostate|least|greatest)\s+)*)"
                  r"(method|lemma|function|predicate|constructor)\s+(?:\{:[^}]*\}\s*)*([\w'?]+)")


def kw(words):
    """A regex for any of words as a keyword: Dafny's identifiers may go on with ' or ?, so assert' is a name."""
    return rf"(?:{words})(?![\w'?])"

CLAUSES = {"requires", "ensures", "decreases", "modifies", "reads", "invariant"}
TOKEN = re.compile(r'\s+|//[^\n]*|@"(?:""|[^"])*"|"(?:\\.|[^"\\\n])*"|\'(?:\\.|[^\'\\\n])\'|[A-Za-z_?][\w\'?]*|\d\w*'
                   r'|:=|:\||::|<==>|==>|<==|==|!=|<=|>=|&&|\|\||\.\.|=>|.', re.S)
# The messages of Dafny 4.11's goals, whose failures take the class of where they are.
GOALS = re.compile("|".join([
    r"assertion might not hold", r"a postcondition could not be proved", r"this loop invariant could not be proved",
    r"this invariant could not be proved", r"a precondition for this call could not be proved",
    r"function precondition could not be proved", r"index out of range", r"lower bound out of range",
    r"upper bound below lower bound", r"element might not be in domain", r"destructor '.*' can only be applied",
    r"value does not satisfy the subset constraints", r"cannot prove termination", r"decreases expression",
    r"cannot establish the existence of LHS values", r"the calculation step between",
    r"possible violation of postcondition of forall statement", r"possible division by zero", r"missing case in match",
    r"might be uninitialized", r"left-hand sides for different forall-statement bound variables"]))


def printed(code):
    """The reply in Dafny's layout, as its parser reads it, or None where it doesn't parse."""
    with tempfile.TemporaryDirectory() as d:
        src, out = Path(d, "reply.dfy"), Path(d, "printed.dfy")
        src.write_text(code)
        p = subprocess.run(["dafny", f"/dprint:{out}", "/noVerify", "/compile:0", "/noResolve", "/noIncludes", str(src)],
                           capture_output=True, text=True, timeout=600, cwd=d)
        return re.sub(r"\A(//.*\n)*\n?", "", out.read_text()) if p.returncode == 0 and out.exists() else None


def indent(x):
    return len(x) - len(x.lstrip(" "))


def body(lines, k):
    """The lines of the body of the declaration at line k, from its "{" to its "}", or None if it has none."""
    j, n = k + 1, indent(lines[k])
    while j < len(lines) and (indent(lines[j]) > n or not lines[j].strip()):
        j += 1
    if j == len(lines) or lines[j] != " " * n + "{":
        return None
    return j, lines.index(" " * n + "}", j)


def layout(code):
    """code as Dafny's parser reads it: its printing, the printing's lines and tokens, code's tokens, each printed
    line's first and last token, and for each printed token, by its index, the index of the same token of code,
    where the two agree. The printer drops parentheses it finds redundant, so the verifier sees code itself, and
    the printing only shows where its statements and clauses are. None where code doesn't parse."""
    text = printed(code)
    if text is None:
        return None
    tp, tc = tokens(text), tokens(code)
    same = {}
    for _ in range(4):  # the printer moves declarations, top-level methods ahead of types, so match what's left again
        left, free = [k for k in range(len(tp)) if k not in same], sorted(set(range(len(tc))) - set(same.values()))
        blocks = difflib.SequenceMatcher(None, [tc[k][0] for k in free], [tp[k][0] for k in left], autojunk=False)
        if not (blocks := [b for b in blocks.get_matching_blocks() if b.size]):
            break
        same.update((left[j + k], free[i + k]) for i, j, n in blocks for k in range(n))
    at, on = [m.start() for m in re.finditer("^", text, re.M)], {}  # each printed line's first and last token
    for k, (_, o) in enumerate(tp):
        j = bisect.bisect_right(at, o) - 1
        on[j] = (on.get(j, (k, k))[0], k)
    return text, text.split("\n"), tp, tc, on, same


def tokens(text):
    """Dafny's tokens in text, as (token, offset), without whitespace or comments, block comments nested."""
    out, i = [], 0
    while i < len(text):
        if text.startswith("/*", i):
            depth, i = 1, i + 2
            while depth and i < len(text):
                depth, i = (depth + (1 if text[i] == "/" else -1), i + 2) if text.startswith(("/*", "*/"), i) else (depth, i + 1)
            continue
        t = TOKEN.match(text, i).group()
        if not t.isspace() and not t.startswith("//"):
            out.append((t, i))
        i += len(t)
    return out


def same_program(a, b):
    """Whether a and b parse, and to one program, as Dafny prints them, but for the comments it numbers _ with."""
    return None not in (x := printed(a), y := printed(b)) and [t for t, _ in tokens(x)] == [t for t, _ in tokens(y)]


def clause_end(tc, k, stop):
    """Where the clause whose keyword is token k of tc ends, before the next clause at its depth or token stop."""
    depth = 0
    for j in range(k + 1, stop):
        x = tc[j][0]
        if depth == 0 and x in CLAUSES:
            break
        depth += (x in "([{") - (x in ")]}")
    else:
        j = stop
    return tc[j - 1][1] + len(tc[j - 1][0])


def splice(t, code, found):
    """The reply code, laid out as found, with its posed method's signature, requires, modifies and ensures the
    task's, and its decreases its own, or None where it has no top-level method of the posed name with a body,
    or more than one. The same change to code's printing must give the same program, so that it's the posed
    method that changed, whatever the printer moved."""
    text, lines, tp, tc, on, same = found
    at = [k for k, x in enumerate(lines) if (m := DECL.match(x)) and m.group(1) == m.group(2) == "" and
          m.group(3) == "method" and m.group(4) == t["name"]]
    if len(at) != 1 or (b := body(lines, at[0])) is None:
        return None
    pm, pb = next(k for k in range(on[at[0]][0], on[at[0]][1] + 1) if tp[k][0] == "method"), on[b[0]][0]
    if None in (m := same.get(pm), brace := same.get(pb)):
        return None
    sig = "".join(x + "\n" for x in t["signature"].rstrip("\n").split("\n") if not re.match(r"  decreases\b", x))

    def put(toks, src, a, z):  # the signature in place of the header from token a to z, with its decreases
        keep = [src[toks[k][1]:clause_end(toks, k, z)] for k in range(a, z) if toks[k][0] == "decreases" and
                sum((x in "([{") - (x in ")]}") for x, _ in toks[a:k]) == 0]
        return src[:toks[a][1]] + sig + "".join(f"  {x}\n" for x in keep) + src[toks[z][1]:]
    reply = put(tc, code, m, brace)
    return reply if same_program(reply, put(tp, text, pm, pb)) else None


def model(code, name, lemmas=()):
    """What a failure in code, a spliced reply, can take its class from, each as (kind, key, start, end, pstart,
    pend), offsets into code and into its printing: each of the posed method's ensures clauses ("task", its
    index), each helper's ("helper", its line), each proof statement ("stmt", its kind) and each loop invariant
    ("invariant", None), with code's printing. Statements are read off the printing; clauses from the tokens of
    code and of its printing, between a header's first token and its body's brace, since the printer may
    reorder them. lemmas are the prelude's and preamble's lemmas. None where code doesn't parse."""
    if (found := layout(code)) is None:
        return None
    text, lines, tp, tc, on, same = found
    decls = [m for x in lines if (m := DECL.match(x))]
    ghosts = {m.group(4) for m in decls if m.group(3) == "lemma" or "ghost" in m.group(2)} | set(lemmas)
    lemmas = ghosts - {m.group(4) for m in decls if m.group(3) in ("method", "constructor") and "ghost" not in m.group(2)}
    out = []

    def scan(toks, word, a, z):  # the clauses of kind word at depth 0 from token a to z, as offsets
        depth, found = 0, []
        for k in range(a, z):
            if depth == 0 and toks[k][0] == word:
                found.append((toks[k][1], clause_end(toks, k, z)))
            depth += (toks[k][0] in "([{") - (toks[k][0] in ")]}")
        return found

    def clauses(word, head, brace):  # in the header from printed line head to brace, in code and its printing
        a, z = same.get(on[head][0]), same.get(on[brace][0])
        mine, its = [] if None in (a, z) else scan(tc, word, a, z), scan(tp, word, on[head][0], on[brace][0])
        return [x + y for x, y in zip(mine, its)] if len(mine) == len(its) else []

    def braces(line):
        return sum((x == "{") - (x == "}") for x, _ in tokens(line))

    for k, x in enumerate(lines):
        if not (m := DECL.match(x)) or (b := body(lines, k)) is None:
            continue
        posed = m.group(1) == m.group(2) == "" and m.group(3) == "method" and m.group(4) == name
        out += [("task" if posed else "helper", n if posed else k, *c) for n, c in enumerate(clauses("ensures", k, b[0]))]
        if m.group(3) in ("function", "predicate"):
            continue
        ghost = m.group(3) == "lemma" or "ghost" in m.group(2)
        stmts = []
        for j in range(b[0] + 1, b[1]):
            s = lines[j].strip()
            if not s or s[0] in "{}" or re.match(kw("invariant|decreases|modifies|ensures|requires|reads"), s):
                continue
            n, e, depth = indent(lines[j]), j, braces(lines[j])
            ended = depth == 0 and s.endswith((";", "}"))
            for q in range(j + 1, b[1]):  # a statement goes on while a brace is open, or through a loop's clauses and body
                t = lines[q].strip()
                if not t:
                    continue
                if not (depth > 0 or not ended and (indent(lines[q]) > n or indent(lines[q]) == n and t.startswith("{"))):
                    break
                e, depth = q, depth + braces(lines[q])
                ended = depth == 0 and t.endswith((";", "}"))
            if re.match(kw("while|for"), s):
                brace = next((q for q in range(j + 1, e + 1) if lines[q] == " " * n + "{"), None)
                out += [("invariant", None, *c) for c in clauses("invariant", j, brace)] if brace else []
                continue
            whole = "\n".join(lines[j:e + 1])
            inside = ghost or any(a < j <= z for a, z in stmts)  # ghost code: a lemma's, or a proof statement's
            kind = ("assert" if re.match(kw("assert"), s) else "calc" if re.match(kw("calc"), s) else
                    "forall" if re.match(kw("forall"), s) and ":=" not in whole and
                    any(re.match(" " * (n + 2) + kw("ensures"), x) for x in lines[j + 1:e + 1]) else
                    "call" if (c := re.fullmatch(r"([\w'?.]+)(?:<.*>)?\(.*\);", s)) and c.group(1).split(".")[-1] in lemmas else
                    "such" if e == j and ":|" in s and (re.match(r"ghost\s+var(?![\w'?])", s) or inside and
                                                        re.match(r"(var(?![\w'?])|[\w'?.]+\s*(,\s*[\w'?.]+\s*)*:\|)", s)) else None)
            if kind and None not in (a := same.get(on[j][0]), z := same.get(on[e][1])):
                stmts.append((j, e))
                out.append(("stmt", kind, tc[a][1], tc[z][1] + len(tc[z][0]), tp[on[j][0]][1], tp[on[e][1]][1] + len(tp[on[e][1]][0])))
    return out, text


def owner(items, e, starts):
    """The item of items that the failure e takes its class from, or None if it costs every part. starts holds
    each line's offset, less the reply's, in the program verified."""
    line, message, source, related, col = e
    if source != "Verifier" or not GOALS.search(message) or line < 1:
        return None
    if message.startswith("a postcondition could not be proved"):  # at a return path: its clause is what failed
        at = [starts[x - 1] + c for x, c in related if x >= 1]
        return next((it for it in items if it[0] in ("task", "helper") and any(it[2] <= x < it[3] for x in at)), None)
    x = starts[line - 1] + col
    return max((it for it in items if it[2] <= x < it[3]), key=lambda it: it[2], default=None)


def drop(code, found, items, at=2):
    """code with each item of found dropped, a helper's ensures together, each in place and keeping its lines.
    The items' offsets into code are it[at] and it[at + 1]: at is 4 for code's printing."""
    todo = {it for it in items if it[0] == "helper" and it[1] in {f[1] for f in found if f[0] == "helper"}} | set(found)
    todo = [it for it in todo if not any(o != it and o[at] <= it[at] and it[at + 1] <= o[at + 1] for o in todo)]  # one inside another goes with it
    for it in sorted(todo, key=lambda it: -it[at]):
        kind, key, a, z = it[0], it[1], it[at], it[at + 1]
        text = code[a:z]
        keep = "\n" * text.count("\n")
        if key == "such":  # its variable keeps its type, inferred from the condition, whose well-formedness rests on false
            i, j = text.index(":|"), text.rindex(";")
            new = text[:i + 2] + " true || (" + text[i + 2:j] + ")" + text[j:]
        else:
            new = ("ensures true" if kind in ("task", "helper") else "invariant true" if kind == "invariant" else
                   "assert " + (re.match(r"assert(?![\w'?])\s*(?:\{:[^}]*\}\s*)*([\w'?]+\s*:(?![:|=]))?", text).group(1) or "") + "true;"
                   if key == "assert" else "") + keep
        code = code[:a] + new + code[z:]
    return code


def verify(text):
    """Dafny's errors on text under the canonical seed and SEEDS shuffled ones, each error once."""
    def run(seed):
        try:
            errs, status = D.dafny("verify", text, *OPTIONS, *h.DAFNY[2:],
                                   *([] if seed is None else ["--boogie", f"/randomSeed:{seed}"]))
        except subprocess.TimeoutExpired:
            return [(0, "timed out", "Dafny", (), 0)]
        return errs or ([] if re.search(r"verified, 0 errors\s*$", status) else [(0, status.strip()[-200:], "Dafny", (), 0)])
    with ThreadPoolExecutor(4) as ex:
        return sorted({e for errs in ex.map(run, [None, *range(1, D.SEEDS + 1)]) for e in errs})


def parts(t, code, errs):
    """Whether each part counts, the task's ensures clauses in order and then the reply's other goals, and how
    many times the reply was verified. code is the spliced reply, and errs its errors."""
    base = D.PRELUDE + t["preamble"]
    line_starts = lambda c: [m.start() - len(base) for m in re.finditer("^", base + c, re.M)]
    lemmas = {m.group(4) for x in base.split("\n") if (m := DECL.match(x)) and (m.group(3) == "lemma" or "ghost" in m.group(2))}
    gone, mine, runs = set(), False, 1
    for k in range(ROUNDS + 1):
        if k:
            errs, runs = verify(base + code), runs + 1
        if not errs or k == ROUNDS or (found := model(code, t["name"], lemmas)) is None:
            break
        items, text = found
        found = {owner(items, e, line_starts(code)) for e in errs}
        if k == ROUNDS - 1 and None not in found:  # the fallback: every proof statement and invariant left goes too
            found |= {it for it in items if it[0] in ("stmt", "invariant")}
        if None in found or not same_program(new := drop(code, found, items), drop(text, found, items, 4)):
            break  # a failure that costs every part, or a drop that isn't where the printing has it
        code = new
        gone |= {it[1] for it in found if it[0] == "task"}
        mine |= any(it[0] != "task" for it in found)
    n = sum(1 for k, _ in D.items(t["signature"])[0]["clauses"] if k == "ensures")
    return [not errs and k not in gone for k in range(n)] + [not errs and not mine], runs


def triage(t, frozen, text, cases, n):
    """Each held-out input the verified reply isn't right on, as (index, discrepancy, limit or undecided,
    what happened), and each input's time."""
    outs = D.run(text, [{"fn": t["name"], "args": [D.enc(a) for a in args], "n": n} for args, _ in cases], D.TIME)
    if isinstance(outs[0], tuple):
        return [(None, "limit", "doesn't compile: " + outs[0][1][:200])], []
    out = []
    for k, ((args, _), o) in enumerate(zip(cases, outs)):
        if "ok" in o:
            held = [v for kind, _, v in I.holds(frozen, t["name"], args, tuple(map(D.dec, o["ok"])), 1, R.STEPS) if kind == "ensures"]
            if False in held or None in held:
                out.append((k, "discrepancy" if False in held else "undecided", f"{R.a.py(args)} gave {R.a.py(tuple(map(D.dec, o['ok'])))}"[:300]))
        elif "undecided" in o:  # out of time or stack, as running out of depth is in B17
            out.append((k, "limit", o["undecided"]))
        elif o.get("error", "").startswith("the run stopped"):
            out.append((k, "limit", o["error"]))
        else:
            out.append((k, "discrepancy", o.get("error", "a runtime error")))
    return out, [round(o.get("time", 0), 3) for o in outs]


def score(t, code, key, split=S.SPLIT):
    """The reward for code, a reply to the Dafny task t, with what recomputing it needs: the hashes of the
    reply, the port's spec, the task's and the held-out inputs, and the verifier, target and machine (D128)."""
    split = S.load(split)
    S.check_secret(key, split)
    found = (h.tool_version(["dafny", "--version"]), h.tool_version(["z3", "--version"]))
    found += ("python " + ".".join(platform.python_version_tuple()[:2]),)
    if found != (VERSION, SOLVER, TARGET):
        raise RuntimeError(f"Dafny, its solver and the target are {found}, not the pinned {(VERSION, SOLVER, TARGET)}")
    src, stem = t["port"].split("/")[1:]
    port = h.load_b17_task(h.POOL / src / f"{stem}.b17", 1, f"pool/{src}")
    frozen = syntax.parse(port["frozen"].encode(), 1)
    spec_sha = H.hashes(frozen, 1)[t["name"]][1]
    cases = R.inputs(port, frozen, key, spec_sha, split, pool=True)  # drawn before the reply is read
    out = {"task": t["id"], "port": port["id"], "reply_sha256": None if code is None else h.sha(code),
           "port_spec_sha256": spec_sha, "spec_sha256": h.sha(D.PRELUDE + t["preamble"] + t["signature"]),
           "inputs_sha256": h.sha(repr([R.a.py(args) for args, _ in cases])),
           "verifier": {"dafny": VERSION, "solver": SOLVER, "seeds": D.SEEDS, "resource_limit": h.RESOURCE_LIMIT,
                        "options": [D.REFRESH, *OPTIONS, *h.DAFNY[2:]]},
           "target": f"python {platform.python_version()}",
           "machine": f"{platform.platform()} {platform.machine()}, {os.cpu_count()} cores"}
    found = None if code is None else layout(code)
    if found is None:
        return out | {"reward": 0.0}
    lines, reply = found[1], splice(t, code, found)
    python = set(re.findall(r"(?m)^(?:(?:abstract|replaceable)\s+)*module\s+(?:\{:[^}]*\}\s*)*([\w'?]+)", found[0]))
    if reply is None or h.violations(code) or any((m := DECL.match(x)) and body(lines, k) is None for k, x in enumerate(lines)) \
            or python & sys.stdlib_module_names:  # compiled, a module of Python's name would stand in for Python's

        return out | {"reward": 0.05}
    text = D.PRELUDE + t["preamble"] + reply
    with tempfile.TemporaryDirectory() as d:
        Path(d, "task.dfy").write_text(text)
        p = subprocess.run(["dafny", "audit", D.REFRESH, "task.dfy"], capture_output=True, text=True, timeout=600, cwd=d)
    if p.returncode or not re.search(r"completed with 0 findings", p.stdout):  # it doesn't resolve, or has an axiom
        return out | {"reward": 0.05}
    if errs := verify(text):
        counts, runs = parts(t, reply, errs)
        return out | {"reward": 0.20 + 0.30 * sum(counts) / len(counts), "parts": counts, "verifications": runs}
    n = len(I._clauses(next(it for it in frozen.items[3:] if it.items[0].text == "spec" and it.items[1].text == t["name"]), "returns"))
    wrong, times = triage(t, frozen, text, cases, n)
    return out | {"reward": 0.0 if any(w[1] == "discrepancy" for w in wrong) else 0.80 if wrong else 0.90, "triage": wrong,
                  "times": times}
