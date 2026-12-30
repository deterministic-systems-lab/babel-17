"""WP11's entry checks (D123): whether a B17 task, with a reference def, may enter the pool.

    uv run --no-project gym/pool.py [TASK ...]

A task enters when:
1. its module, with no def, passes tier 0, its spec doesn't list panic, and no ensures clause is a
   top-level and;
2. vacuity shows its requires can hold, and judges no ensures clause trivial (D121);
3. its reference def verifies under D23's seeds;
4. mutants on that def tries at least one, and each survivor whose output differs on the tests' inputs
   is an answer the spec means to allow, reviewed and listed in ALLOWED;
5. the held-out draws keep 25 inputs, and on each the reference def's checked run ends within 20M
   steps with every ensures clause decided true, as a reply's must for the reward's top tier;
6. no def that returns a trivial answer verifies (D127): a constant, an empty vector, a constructor
   or a parameter for each result. Too many such defs, or a result with none, fails it too.

Every check runs whatever the others find, and each task's results print as a JSON line. Check 5's
inputs come from the secret, so what's printed of it names none of them. With no TASK it runs the 35
ports, B17-0's 20 seed programs and B17-1's 15, bfs among them, and the pool's ports in gym/pool/. The 35
stay out of the pool, so running them tests the checks, and their results are in gym/pool-ports.jsonl.
The pool's ports' results are in gym/pool.jsonl, and a port that passes all six is in the pool.

    uv run --no-project gym/pool.py --try PATH [--skip-mutants]

runs the checks on a port being written, with a made-up key in place of the secret, so check 5's
inputs aren't the pool's.
"""
import itertools
import json
import math
import sys
from pathlib import Path

import harness as h
import reward as R
import split as S

sys.path.insert(0, str(h.B17C))
import agent
import goals as G
import hashing as H
import interp as I
import spec as W
import syntax
import verify as V

# Survivors whose output differs, reviewed as answers the spec allows: task -> {"change at path": why}.
ALLOWED = {
    "b17/min_index": {"(< (idx a i) (idx a m)) -> (<= (idx a i) (idx a m)) at 2.3.6.1": "the last smallest element, not the first"},
    "b17-1/longest_palindrome_substring": {"(> n best_len) -> (>= n best_len) at 2.5.8.9.1.2": "the last longest palindrome, not the first"},
    "pool/vericoding/DS0004": {"(< (idx a (idx r j)) (idx a (idx r m))) -> (<= (idx a (idx r j)) (idx a (idx r m))) at 2.4.11.8.1":
                               "tied elements' indices in the other order, as an argsort that isn't stable may give"},
    "pool/vericoding/DA0366": {"(< acc best_total) -> (<= acc best_total) at 2.8.13.1.2": "the last best starting task, not the first"},
    "pool/vericoding/DA0647": {"(> (* m bt) (* bs tw)) -> (>= (* m bt) (* bs tw)) at 2.8.12.2.9.1":
                               "the last mixture of the highest density, not the first"},
    "pool/vericoding/DA0257": {"(> t best_t) -> (>= t best_t) at 2.5.9.1": "the last box type that carries the most hamsters, not the first"},
    "pool/vericoding/DA0047": {"(< cu best_cost) -> (<= cu best_cost) at 2.5.8.1": "the last t of the least cost, not the first"},
    "pool/vericoding/DV0069": {"0 -> -1 at 2.6.1.2.2": "another answer where nums isn't a permutation, where the spec fixes none",
                               "0 -> 1 at 2.6.2.1": "another answer where nums isn't a permutation, where the spec fixes none"},
}

TRIVIAL_MAX = 1024  # check 6's defs, past which it can't be complete (D127)


def trivial_defs(frozen, spec, same=None, ints=()):
    """Check 6's candidates (D127): what each trivial def returns, one candidate per result, in
    order, or None when a result has no candidate or there are more than TRIVIAL_MAX. For D128's
    Dafny tasks, same(a, b) says whether a parameter of type a may stand for a value of type b, and
    ints are more integers to try."""
    sec = {s.items[0].text: s.items[1:] for s in spec.items[2:]}
    params = [(q.items[0].text, q.items[1]) for q in sec.get("params", ())]
    same = same or (lambda a, b: syntax._print(a) == syntax._print(b))
    lits, todo = list(dict.fromkeys(ints)), [spec]
    while todo:
        x = todo.pop(0)
        if isinstance(x, syntax.Form):
            todo.extend(x.items)
        elif isinstance(x, syntax.Int) and x.value not in lits:
            lits.append(x.value)
    datas = {it.items[1].text: it for it in frozen.items[3:] + I.CORE1.items[3:] if it.items[0].text == "data"}

    def subst(t, env):
        if isinstance(t, syntax.Sym):
            return env.get(t.text, t)
        return syntax.Form(tuple(subst(x, env) for x in t.items)) if isinstance(t, syntax.Form) else t

    def combos(lists):
        if math.prod(map(len, lists)) > TRIVIAL_MAX:
            raise OverflowError
        return [" ".join(c) for c in itertools.product(*lists)]

    def cands(t, inner):  # inside a constructor's fields, a data type gets no constructor with fields
        own = [q for q, qt in params if same(qt, t)]
        head, args = (t.items[0].text, t.items[1:]) if isinstance(t, syntax.Form) else (t.text, ())
        if head == "i64":
            return [str(v) for v in dict.fromkeys([0, 1, -1] + lits)] + own
        if head == "bool":
            return ["true", "false"] + own
        if head == "vec":
            return ["(vec-new)"] + own
        if head == "tuple":
            return [f"(tuple {c})" for c in combos([cands(a, inner) for a in args])] + own
        if head not in datas:
            return own
        d = datas[head]
        env = dict(zip((x.text for x in d.items[2].items), args))
        out = []
        for ctor in d.items[3:]:
            if len(ctor.items) == 1:
                out.append(f"({ctor.items[0].text})")
            elif not inner:
                out += [f"({ctor.items[0].text} {c})" for c in combos([cands(subst(f.items[1], env), True) for f in ctor.items[1:]])]
        return out + own

    try:
        per = [cands(r.items[1], False) for r in sec["returns"]]
        return combos(per) if all(per) else None
    except OverflowError:
        return None


def trivial_answer(task, frozen, spec, subset):
    """Check 6 (D127): trivial defs, each tried until one verifies. Returns how many passed tier 0
    and the first that verifies, or None for both when trivial_defs gives none."""
    if (defs := trivial_defs(frozen, spec)) is None:
        return None, None
    tried = 0
    for c in defs:
        text = f"{task['frozen'].rstrip()[:-1]}\n  (def {task['name']} (body (return {c}))))"
        try:
            rows = V.verify(syntax.parse(text.encode(), subset), subset=subset)[0]
        except (syntax.ParseError, ValueError):  # fails tier 0, so it isn't counted
            continue
        tried += 1
        if all(r["verdict"] == "proved" for r in rows):
            return tried, f"(return {c})"
    return tried, None


def entry(task, key, split):
    """The six checks on a task whose solution holds its reference def: each's evidence and verdict."""
    subset, name = task.get("subset", 0), task["name"]
    frozen, ref = (syntax.parse(task[k].encode(), subset) for k in ("frozen", "solution"))
    spec = next(it for it in frozen.items[3:] if it.items[0].text == "spec")
    spec_sha = H.hashes(frozen, subset)[name][1]
    if not {syntax._print(it) for it in frozen.items[3:]} <= {syntax._print(it) for it in ref.items[3:]}:
        raise ValueError(f"{task['id']}: the reference doesn't hold the task's items as posed")
    out = {"task": task["id"], "spec_sha256": spec_sha}

    tier0 = [d["code"] for d in agent.tier0(frozen, subset)]
    ands = [syntax._print(c) for cl in G.clauses(spec, "ensures") for c in cl if syntax._head(c) == "and"]
    panic = h.allows_panic(task)
    out[1] = {"pass": not tier0 and not panic and not ands, "tier0": tier0, "panic": panic, "and": ands}

    vac = next(e for e in W.vacuity(frozen, subset) if e["item"] == f"spec {name}")
    trivial = [r["clause"] for r in vac["ensures"] if r["trivial"]]
    out[2] = {"pass": vac["requires"]["verdict"] == "satisfiable" and not trivial, "requires": vac["requires"]["verdict"],
              "trivial": trivial, "unjudged": [r["clause"] for r in vac["ensures"] if r["trivial"] is None]}

    rows = V.verify(ref, subset=subset)[0]
    failed = [f"{r['family']} {r['node']}: {r['verdict']}" for r in rows if r["verdict"] != "proved"]
    out[3] = {"pass": not failed, "goals": len(rows), "failed": failed}

    if failed:  # mutants needs a def that verifies, so a mutant's failure is its own
        out[4] = {"pass": False, "mutants": None}
    else:
        muts = W.mutants(ref, name, subset)
        differ = [m for m in muts if m["killed"] is None and m["differs_at"] is not None]
        allowed = ALLOWED.get(task["id"], {})
        out[4] = {"pass": bool(muts) and all(f"{m['change']} at {m['path']}" in allowed for m in differ),
                  "mutants": len(muts), "by_test": sum(m["killed"] == "test" for m in muts),
                  "by_verifier": sum(m["killed"] == "verifier" for m in muts),
                  "survivors": sum(m["killed"] is None for m in muts), "differ": differ}

    try:
        cases = R.inputs(task, frozen, key, spec_sha, split, pool=True)
    except ValueError as e:  # too few kept, which names no input
        out[5] = {"pass": False, "kept": str(e)}
    else:
        try:
            wrong = R.triage(task, frozen, ref, cases)
        except Exception as e:  # whose message may name an input
            raise RuntimeError(f"{task['id']}: check 5 raised {type(e).__name__}") from None
        out[5] = {"pass": not wrong, "kept": R.INPUTS, "wrong": [(k, kind) for k, kind, _ in wrong]}  # not the inputs
    tried, verifies = trivial_answer(task, frozen, spec, subset)
    out[6] = {"pass": tried is not None and verifies is None, "tried": tried, "verifies": verifies}
    out["enters"] = all(out[k]["pass"] for k in range(1, 7))
    return out


def main(argv):
    if argv[:1] == ["--try"]:
        skip = "--skip-mutants" in argv
        if skip:  # check 4 takes minutes on a large def
            W.mutants = lambda *a: [{"killed": "test", "differs_at": None, "change": "skipped", "path": ""}]
        path = Path(argv[1]).resolve()
        out = entry(h.load_b17_task(path, 1, f"pool/{path.parent.name}"), b"made-up key, not the secret", S.load())
        if skip:
            out[4], out["enters"] = {"pass": None, "skipped": True}, None
        print(json.dumps(out))
        for k in range(1, 7):
            verdict = {True: "pass", False: "FAIL", None: "skipped"}[out[k]["pass"]]
            print(f"check {k}: {verdict} {json.dumps({a: b for a, b in out[k].items() if a != 'differ'})[:600]}")
        ok = all(out[k]["pass"] for k in range(1, 7) if not (skip and k == 4))
        print("doesn't enter" if not ok else "enters but for check 4, which was skipped" if skip else "enters")
        return
    split, key = S.load(), S.secret()
    S.check_secret(key, split)
    tasks = h.load_tasks() + [h.load_b17_task(h.SUITE1 / "bfs.b17", 1)] + h.load_pool()
    for t in tasks:
        if t.get("lang") == "b17" and (not argv or t["id"] in argv):
            print(json.dumps(entry(t, key, split)), flush=True)


if __name__ == "__main__":
    main(sys.argv[1:])
