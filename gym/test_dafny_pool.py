"""Self-check for D128's Dafny tasks: uv run --no-project gym/test_dafny_pool.py

Needs Dafny 4.11 and z3 on PATH, but not the secret: check 3's inputs here come from a made-up one.
Runs the five checks on DA0023, which passes them all, then check 4 on copies of it that change a
requires and an ensures, which it catches, and on one whose ensures Dafny can't compile, which it
leaves to review. Takes about a minute.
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


def check4(old, new):
    """Check 4 on DA0023 with old replaced by new in its signature."""
    text = PATH.read_text()
    sig = text.split("//== signature\n")[1].split("//== solution\n")[0]
    assert sig.count(old) == 1
    with tempfile.TemporaryDirectory() as d:
        (Path(d) / "vericoding").mkdir()
        (Path(d) / "vericoding" / "DA0023.dfy").write_text(text.replace(sig, sig.replace(old, new)))
        return D.check4(D.load(Path(d) / "vericoding" / "DA0023.dfy"), port, frozen, ref, spec)


out = check4("  requires a != b\n", "  requires a != b + 1\n")
assert not out["pass"] and out["first"][0].startswith("('requires'"), out
out = check4("+ 15 * min_entrance_distance(get_entrance(a, m, k), get_entrance(b, m, k), n)\n              + min",
             "+ 16 * min_entrance_distance(get_entrance(a, m, k), get_entrance(b, m, k), n)\n              + min")
assert not out["pass"] and out["first"][0].startswith("('ensures 2'"), out
out = check4("  ensures result >= 0\n", "  ensures exists s: seq<int> :: |s| == 0 && result >= 0\n")
assert not out["pass"] and out["undecided_in_dafny"] == ["b17ensures_0"], out
D.REVIEWED["pool-dafny/vericoding/DA0023"] = {"ensures 0": "a test: Dafny can't compile it"}
assert check4("  ensures result >= 0\n", "  ensures exists s: seq<int> :: |s| == 0 && result >= 0\n")["pass"]
print("ok", file=sys.stderr)
