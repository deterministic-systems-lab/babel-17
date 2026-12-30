"""Self-check for D128's Dafny tasks: uv run --no-project gym/test_dafny_pool.py

Needs Dafny 4.11 and z3 on PATH, but not the secret: check 3's inputs here come from a made-up one.
Runs the five checks on DA0023, which passes them all, then check 4 on copies of it that change a
requires and an ensures, which it catches, and on one whose ensures Dafny can't compile, which it
leaves to review. Then check 1 on copies that add a requires without a space after it, or glued to
the header, widen a data type's field, hold a block comment, or add an ensures after a comment line,
and check 5 on copies of DV0162 that returning its input meets, and of DA0023 that a literal only
Dafny's spec has, in hex, meets. Takes a few minutes.
"""
import sys
import tempfile
from pathlib import Path

import dafny_pool as D
import harness as h
import split as S
import syntax

KEY, SPLIT = b"not the real secret", S.load()
PATH = D.DIR / "vericoding" / "DA0023.dfy"

out = D.entry(D.load(PATH), KEY, SPLIT)
assert out["enters"], out
port = h.load_b17_task(h.POOL / "vericoding" / "DA0023.b17", 1, "pool/vericoding")
frozen, ref = (syntax.parse(port[k].encode(), 1) for k in ("frozen", "solution"))
spec = next(it for it in frozen.items[3:] if it.items[0].text == "spec")
SHA = out["port_spec_sha256"]


def check4(old, new):
    """Check 4 on DA0023 with old replaced by new in its signature."""
    text = PATH.read_text()
    sig = text.split("//== signature\n")[1].split("//== solution\n")[0]
    assert sig.count(old) == 1
    with tempfile.TemporaryDirectory() as d:
        (Path(d) / "vericoding").mkdir()
        (Path(d) / "vericoding" / "DA0023.dfy").write_text(text.replace(sig, sig.replace(old, new)))
        return D.check4(D.load(Path(d) / "vericoding" / "DA0023.dfy"), port, frozen, ref, spec, SHA)


out = check4("  requires a != b\n", "  requires a != b + 1\n")
assert not out["pass"] and out["first"][0].startswith("('requires 7'"), out
out = check4("+ 15 * min_entrance_distance(get_entrance(a, m, k), get_entrance(b, m, k), n)\n              + min",
             "+ 16 * min_entrance_distance(get_entrance(a, m, k), get_entrance(b, m, k), n)\n              + min")
assert not out["pass"] and out["first"][0].startswith("('ensures 2'"), out
out = check4("  ensures result >= 0\n", "  ensures exists s: seq<int> :: |s| == 0 && result >= 0\n")
assert not out["pass"] and out["undecided_in_dafny"] == ["b17ensures_0"], out
D.REVIEWED["pool-dafny/vericoding/DA0023"] = {"ensures 0": "a test: Dafny can't compile it"}
assert check4("  ensures result >= 0\n", "  ensures exists s: seq<int> :: |s| == 0 && result >= 0\n")["pass"]


def variant(rel, old, new):
    """The task gym/pool-dafny/rel with old replaced by new throughout, its port, and the port's frozen module and spec."""
    text = (D.DIR / rel).read_text()
    assert old in text
    with tempfile.TemporaryDirectory() as d:
        (Path(d) / rel).parent.mkdir()
        (Path(d) / rel).write_text(text.replace(old, new))
        t = D.load(Path(d) / rel)
    src, stem = t["port"].split("/")[1:]
    port = h.load_b17_task(h.POOL / src / f"{stem}.b17", 1, f"pool/{src}")
    frozen = syntax.parse(port["frozen"].encode(), 1)
    return t, port, frozen, next(it for it in frozen.items[3:] if it.items[0].text == "spec")


t, port, frozen, spec = variant("vericoding/DV0162.dfy", "  requires |a| > 0\n", "  requires(|a| > 1)\n  requires |a| > 0\n")
assert not D.check1(t, frozen, spec)["pass"]
t, port, frozen, spec = variant("algoveri/splaytree_splay.dfy", "val: i64", "val: int")
assert not D.check1(t, frozen, spec)["pass"]
t, port, frozen, spec = variant("vericoding/DV0162.dfy", "  ensures |result| == |a| - 1\n", "  ensures result == a || |result| == |a| - 1\n")
t["signature"] = t["signature"].replace("ensures forall i: int :: 0 <= i < |result| ==> result[i] == a[i + 1]",
                                        "ensures result == a || (forall i: int :: 0 <= i < |result| ==> result[i] == a[i + 1])")
assert D.check5(t, port, frozen, spec)["verifies"], "returning a meets the weakened spec"
t, port, frozen, spec = variant("vericoding/DV0162.dfy", "returns (result: vec<i64>)\n  requires |a| > 0",
                                "returns (result: vec<i64>)requires |a| > 1\n  requires |a| > 0")
assert not D.check1(t, frozen, spec)["pass"]
t, port, frozen, spec = variant("vericoding/DV0162.dfy", "//== solution\n", "//== solution\n/* a comment */\n")
assert not D.check1(t, frozen, spec)["pass"]
t, port, frozen, spec = variant("vericoding/DA0023.dfy", "  ensures result >= 0\n", "  ensures result >= 0 && (result == 123 || true)\n")
t["signature"] = t["signature"].replace("    result == min_travel_time(", "    result == 0x7B || result == min_travel_time(")
assert D.check5(t, port, frozen, spec)["verifies"], "123 meets the weakened spec"
t, port, frozen, spec = variant("vericoding/DV0162.dfy", "//== solution\n", "//== solution\n")
t["signature"] += "  // a comment\n  ensures |result| > 0\n"
assert not D.check1(t, frozen, spec)["pass"]
print("ok", file=sys.stderr)
