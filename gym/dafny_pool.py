"""D128's Dafny tasks: each of the pool's ports posed in Dafny for D31's model, and the five checks
one passes to enter D31's pool.

    uv run --no-project gym/dafny_pool.py [TASK ...]
    uv run --no-project gym/dafny_pool.py --try PATH

A Dafny task is gym/pool-dafny/SOURCE/ID.dfy, paired with the port gym/pool/SOURCE/ID.b17. After
prelude.dfy come its preamble, the port's data types and ghost-fns, with any lemma their
well-formedness needs; its signature, the port's spec with one clause for each of the port's; and
its solution, a reference method under that signature, with its helpers. Each top-level item starts
at column 0, each clause on a line of its own, and each body between a "{" and a "}" alone at column 0.

A Dafny task enters when its port is in the pool and:
1. it resolves, with none of the harness's banned constructs, no item without a body, no compiled
   item in its preamble, and the port's parameter names, domains and number of clauses;
2. its reference verifies under the canonical seed and SEEDS shuffled ones (D23);
3. compiled, the reference is right under the port's spec on each of the port's 25 held-out inputs,
   within a tenth of TIME;
4. the two specs agree: on the port's draws, kept and rejected, on draws apart from D125's
   narrowing, and on either side of each bound it narrowed, each requires clause in order; and on
   each kept input, each ensures clause alone, for the outputs of the port's reference def, its
   mutants and check 6's trivial defs. A clause is true, false, undefined where it calls a function
   outside its requires or applies an operation outside its domain, or undecided, on both sides
   alike, unless REVIEWED says why not. Each language checks a clause's well-formedness assuming the
   clauses before it, so where one of those doesn't hold, a clause undefined on one side may be
   anything on the other;
5. no trivial answer verifies: check 6's defs (D127), written in Dafny.

Each task's results print as a JSON line, with its port and both specs' hashes, and
gym/pool-dafny.jsonl holds them as D128's manifest. Check 3's inputs come from the secret, so what's
printed of it names none of them. --try runs the checks with a made-up key in place of the secret.
"""
import json
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import harness as h
import pool as P
import reward as R
import split as S

sys.path.insert(0, str(h.B17C))
import check as C
import goals as G
import hashing as H
import interp as I
import spec as W
import syntax

DIR = h.GYM / "pool-dafny"
PRELUDE = (DIR / "prelude.dfy").read_text()
SEEDS = 10       # shuffled seeds, besides the canonical one (D23)
TIME = 10.0      # seconds a compiled reply may take on each held-out input (D128)
DRAWS = 50       # check 4's kept inputs, and at most as many rejected ones
CLAUSES = ("requires", "ensures", "decreases", "reads", "modifies")
# Dafny 4.11's updated type inference, on every run: with it, i64 + 1 is an int, as in a B17 spec,
# where Dafny 4.0's inference makes it an i64 that must be in range.
REFRESH = "--type-system-refresh"
# Check 4's disagreements where a side can't decide, reviewed: task -> {"requires" or "ensures K": why}.
REVIEWED = {}

DRIVER = r'''
import json, signal, sys, time
sys.path.insert(0, sys.argv[1])
sys.setrecursionlimit(100_000)
import _dafny, module_
D, req = module_.default__, json.load(sys.stdin)

class Undefined(Exception): pass
class Undecided(Exception): pass
class Timeout(Exception): pass

def attr(name):  # Dafny's Python names double each "_", and add one to a builtin's
    m = name.replace("_", "__")
    return m if hasattr(D, m) else m + "_"

ctors = {c.__bases__[1].__name__: c for c in vars(module_).values()
         if isinstance(c, type) and len(c.__bases__) == 2 and hasattr(c, "_fields")}

def dafny(v):
    if isinstance(v, dict):
        if "seq" in v:
            return _dafny.SeqWithoutIsStrInference([dafny(x) for x in v["seq"]])
        if "tup" in v:
            return tuple(dafny(x) for x in v["tup"])
        return ctors[v["ctor"]](*[dafny(x) for x in v["fields"]])
    return v

def b17(v):
    if isinstance(v, _dafny.Seq):
        return {"seq": [b17(x) for x in v]}
    if hasattr(v, "_fields"):
        return {"ctor": type(v).__bases__[1].__name__, "fields": [b17(x) for x in v]}
    if isinstance(v, tuple):
        return {"tup": [b17(x) for x in v]}
    return v

for f, pre in req["pre"].items():
    def checked(*a, f=getattr(D, attr(f)), pre=getattr(D, attr(pre))):
        if not pre(*a):
            raise Undefined
        return f(*a)
    setattr(D, attr(f), staticmethod(checked))
for f in req["undecided"]:
    def unknown(*a):
        raise Undecided
    setattr(D, attr(f), staticmethod(unknown))

def alarm(*_):
    raise Timeout
signal.signal(signal.SIGALRM, alarm)
for case in req["cases"]:
    t = time.perf_counter()
    signal.setitimer(signal.ITIMER_REAL, req["timeout"])
    try:
        r = getattr(D, attr(case["fn"]))(*map(dafny, case["args"]))
        out = {"ok": [b17(x) for x in (r if case["n"] > 1 else (r,))], "time": time.perf_counter() - t}
    except (Undefined, AttributeError, IndexError, KeyError, ZeroDivisionError):  # outside a function's or operation's domain
        out = {"undefined": True}
    except (Undecided, Timeout, RecursionError, MemoryError) as e:
        out = {"undecided": type(e).__name__}
    except Exception as e:
        out = {"error": f"{type(e).__name__}: {e}"[:200]}
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
    print(json.dumps(out), flush=True)
'''


def load(path):
    """A Dafny task: its sections, its posed method's name, and its port's ID."""
    path = Path(path).resolve()
    parts = re.split(r"^//== (preamble|signature|solution)\n", path.read_text(), flags=re.M)
    sec = dict(zip(parts[1::2], parts[2::2]))
    return dict(id=f"pool-dafny/{path.parent.name}/{path.stem}", port=f"pool/{path.parent.name}/{path.stem}",
                name=re.match(r"method (\w+)", sec["signature"]).group(1), **sec)


def items(text):
    """Top-level items, by the layout: each's kind, whether it's ghost, its name, its header up to its
    first clause, its clauses as (keyword, text), its body or None, and the lines it spans, from 1."""
    lines, out, k = text.split("\n"), [], 0
    while k < len(lines):
        if not lines[k] or lines[k][0] in " \t}" or lines[k].startswith("//"):
            k += 1
            continue
        start, head, clauses = k, [lines[k]], []
        k += 1
        while k < len(lines) and lines[k][:1] in (" ", "\t"):
            word = lines[k].split(None, 1)[0]
            if word in CLAUSES:
                clauses.append([word, lines[k].strip()[len(word):].strip()])
            elif clauses:
                clauses[-1][1] += "\n" + lines[k]
            else:
                head.append(lines[k])
            k += 1
        body = None
        if k < len(lines) and lines[k] == "{":
            end = lines.index("}", k)
            body, k = "\n".join(lines[k + 1:end]), end + 1
        m = re.match(r"(ghost )?(\w+)\s+(?:\{:[^}]*\}\s*)*(\w+)", lines[start])
        out.append(dict(kind=m.group(2) if m else None, ghost=bool(m and m.group(1)), name=m.group(3) if m else None,
                        head="\n".join(head), clauses=[tuple(c) for c in clauses], body=body, lines=(start + 1, k)))
    return out


def params(head, after):
    """(name, type) of each parameter in the parentheses after the word after in head, types without spaces."""
    inner, _ = h.parenthesized(head, head.index("(", re.search(rf"\b{after}\b", head).end()))
    out, depth, cur = [], 0, ""
    for ch in inner + ",":
        depth += (ch in "<([") - (ch in ">)]")
        if ch == "," and depth == 0:
            if cur.strip():
                n, t = cur.split(":", 1)
                out.append((n.replace("ghost ", "").strip(), re.sub(r"\s", "", t)))
            cur = ""
        else:
            cur += ch
    return out


def domain(t):
    """The Dafny type of a port's parameter or result of B17 type t, without spaces (D128)."""
    if isinstance(t, syntax.Sym):
        return t.text
    head, args = t.items[0].text, [domain(a) for a in t.items[1:]]
    if head == "ref":
        return args[0]
    if head in ("vec", "slice"):
        return f"vec<{args[0]}>"
    return f"({','.join(args)})" if head == "tuple" else f"{head}<{','.join(args)}>"


def dafny(cmd, text, *opts, d=None):
    """Dafny's errors on text, as (line, message, source), and the closing status. A translation's
    Python lands in d/task-py."""
    with tempfile.TemporaryDirectory() as tmp:
        f = Path(d or tmp) / "task.dfy"
        f.write_text(text)
        p = subprocess.run(["dafny", *cmd.split(), "--json-output", REFRESH, *opts, str(f)], capture_output=True, text=True,
                           timeout=h.VERIFY_TIMEOUT, cwd=f.parent)
    errs, status = [], p.stdout + p.stderr
    for line in p.stdout.splitlines():
        try:
            j = json.loads(line)
        except ValueError:
            continue
        if j.get("type") == "diagnostic" and j["value"]["severity"] == 1:
            v = j["value"]
            errs.append((v["location"]["range"]["start"]["line"], v["defaultFormatMessage"].split("\n")[0], v["source"]))
        elif j.get("type") == "status":
            status = j["value"]
    return errs, status


def failing_seeds(text):
    """The seeds, of the canonical one (None) and SEEDS shuffled ones, under which text doesn't verify."""
    def bad(seed):
        errs, status = dafny("verify", text, "--error-limit", "0", *h.DAFNY[2:],
                             *([] if seed is None else ["--boogie", f"/randomSeed:{seed}"]))
        return errs or not re.search(r"verified, 0 errors\s*$", status)
    with ThreadPoolExecutor(4) as ex:
        seeds = [None, *range(1, SEEDS + 1)]
        return [s for s, b in zip(seeds, ex.map(bad, seeds)) if b]


def run(text, cases, timeout, pre=None, undecided=()):
    """Each case, {"fn", "args", "n"}, called in text compiled to Python: {"ok": its n results,
    "time"}, or why not. Dafny's errors instead, if text doesn't compile."""
    with tempfile.TemporaryDirectory() as d:
        errs, _ = dafny("translate py", text, "--no-verify", "--include-runtime", "-o", f"{d}/task", d=d)
        if errs:
            return errs
        (Path(d) / "drive.py").write_text(DRIVER)
        req = {"cases": cases, "timeout": timeout, "pre": pre or {}, "undecided": list(undecided)}
        try:
            p = subprocess.run([sys.executable, "-I", f"{d}/drive.py", f"{d}/task-py"], input=json.dumps(req),
                               capture_output=True, text=True, timeout=60 + 2 * timeout * len(cases))
            outs, why = [json.loads(line) for line in p.stdout.splitlines()], p.stderr.strip()[-200:]
        except subprocess.TimeoutExpired:
            outs, why = [], "timed out"
    return outs + [{"error": f"the run stopped: {why}"}] * (len(cases) - len(outs))


def enc(v):
    if isinstance(v, tuple):
        return {"seq": [enc(x) for x in v]}
    if isinstance(v, I.Tup):
        return {"tup": [enc(x) for x in v.items]}
    if isinstance(v, I.Data):
        return {"ctor": v.ctor, "fields": [enc(x) for x in v.fields]}
    return v


def dec(v):
    if isinstance(v, dict):
        if "seq" in v:
            return tuple(dec(x) for x in v["seq"])
        if "tup" in v:
            return I.Tup(tuple(dec(x) for x in v["tup"]))
        return I.Data(v["ctor"], tuple(dec(x) for x in v["fields"]))
    return v


def verdict(o):
    """A Dafny clause's outcome as I.verdicts gives a B17 one."""
    return o["ok"][0] if "ok" in o else "undefined" if "undefined" in o else "undecided" if "undecided" in o else "error"


def check1(t, port_spec):
    sig = items(t["signature"])
    problems = [f"{it['name']} is compiled, in the preamble" for it in items(t["preamble"])
                if it["kind"] == "method" or it["kind"] in ("function", "predicate") and not it["ghost"]]
    problems += [f"{it['name']} has no body" for it in items(t["preamble"] + t["solution"])
                 if it["kind"] in ("function", "predicate", "lemma", "method") and it["body"] is None]
    problems += h.violations(t["preamble"] + t["solution"])
    if len(sig) != 1 or sig[0]["kind"] != "method":
        problems.append("the signature isn't one method")
    else:
        sec = {s.items[0].text: s.items[1:] for s in port_spec.items[2:]}
        for k in ("params", "returns"):
            want = [(q.items[0].text, domain(q.items[1])) for q in sec.get(k, ())]
            if params(sig[0]["head"], t["name"] if k == "params" else "returns") != want:
                problems.append(f"its {k} aren't the port's: {want}")
        for k in ("requires", "ensures"):
            n = sum(1 for c in sig[0]["clauses"] if c[0] == k)
            if n != len(sec.get(k, ())):
                problems.append(f"{n} {k} clauses, where the port has {len(sec.get(k, ()))}")
    if t["signature"].strip() + "\n{" not in t["solution"]:
        problems.append("the solution doesn't hold the signature, followed by its body")
    errs, _ = dafny("resolve", PRELUDE + t["preamble"] + t["solution"])
    return {"pass": not problems and not errs, "problems": problems, "errors": [e[1] for e in errs][:5]}


def check3(t, port, frozen, key, split, spec_sha, n):
    try:
        cases = R.inputs(port, frozen, key, spec_sha, split, pool=True)
    except ValueError as e:  # too few kept, which names no input
        return {"pass": False, "kept": str(e)}
    outs = run(PRELUDE + t["preamble"] + t["solution"], [{"fn": t["name"], "args": [enc(a) for a in args], "n": n}
                                                         for args, _ in cases], TIME)
    if isinstance(outs[0], tuple):
        return {"pass": False, "errors": [e[1] for e in outs][:5]}
    wrong = sum("ok" not in o or any(v is not True for kind, _, v in I.verdicts(frozen, t["name"], args, tuple(map(dec, o["ok"])), 1)
                                     if kind == "ensures") for (args, _), o in zip(cases, outs))
    times = [o["time"] for o in outs if "ok" in o]
    slow = sum(x > TIME / 10 for x in times)
    return {"pass": not wrong and not slow, "inputs": len(cases), "wrong": wrong, "slow": slow,
            "max_time": round(max(times, default=0), 3), "python": sys.version.split()[0]}


def clause_program(t):
    """Text for check 4: the prelude's and preamble's functions compiled, each function's requires as a
    predicate, and each of the posed method's clauses as a predicate; and which predicate checks which
    function's requires."""
    text = re.sub(r"^ghost (function|predicate)", r"\1", PRELUDE + t["preamble"], flags=re.M)
    out, pre = [text], {}
    for it in items(text):
        reqs = [c for k, c in it["clauses"] if k == "requires"]
        if it["kind"] in ("function", "predicate") and reqs:
            head = it["head"][:h.parenthesized(it["head"], it["head"].index("("))[1]]
            head = re.sub(r"^\w+\s+\w+", f"predicate b17pre_{it['name']}", head)
            out.append(f"{head}\n{{\n  " + " && ".join(f"({c})" for c in reqs) + "\n}\n")
            pre[it["name"]] = f"b17pre_{it['name']}"
    sig = items(t["signature"])[0]
    ps = [f"{n}: {ty}" for n, ty in params(sig["head"], t["name"])]
    rs = [f"{n}: {ty}" for n, ty in params(sig["head"], "returns")]
    for kind in ("requires", "ensures"):
        for k, c in enumerate(c for w, c in sig["clauses"] if w == kind):
            out.append(f"predicate b17{kind}_{k}({', '.join(ps + rs * (kind == 'ensures'))})\n{{\n  {c}\n}}\n")
    return "\n".join(out), pre


def outputs(t, port, frozen, ref, spec, kept):
    """For each kept input, the distinct results of the port's reference def, of its mutants on the first
    10, and of check 6's trivial defs."""
    name, mods = t["name"], [(ref, R.STEPS, len(kept))]
    k = next(j for j, it in enumerate(ref.items) if j > 2 and it.items[0].text == "def" and it.items[1].text == name)
    lemmas = {it.items[1].text for it in ref.items[3:] + G.CORE.items[3:] if it.items[0].text == "lemma"}
    for path, new in W._mutations(ref.items[k], lemmas):
        try:
            m = syntax.parse(syntax.canonical(syntax.Form(ref.items[:k] + (W._put(ref.items[k], path, new),) + ref.items[k + 1:])), 1)
            C.types(m, 1)
        except (syntax.ParseError, ValueError):
            continue
        mods.append((m, I.FUEL, 10))
    for c in P.trivial_defs(frozen, spec) or ():
        try:
            mods.append((syntax.parse(f"{port['frozen'].rstrip()[:-1]}\n  (def {name} (body (return {c}))))".encode(), 1), I.FUEL, len(kept)))
        except syntax.ParseError:
            continue
    out = []
    for j, args in enumerate(kept):
        seen = {}
        for m, fuel, first in mods:
            if j < first and isinstance(r := I.run(m, name, args, fuel=fuel, subset=1), I.Ok):
                seen.setdefault(repr(r.results), r.results)
        out.append(list(seen.values()))
    return out


def check4(t, port, frozen, ref, spec):
    name, p, ispec = t["name"], I._Program(frozen, 1), I._spec(frozen, t["name"])
    ps = I._clauses(ispec, "params")
    names, types, reqs = I._names(ps), [I._ground(x, {}) for x in I._types(ps)], I._clauses(ispec, "requires")
    seed = int(h.sha(port["id"])[:16], 16)  # public: these aren't the held-out inputs
    kept, rejected, wide, edges = [], [], [], []
    with I._deep(I.DEPTH):
        gen = I._Draws(p, seed)
        for _ in range(I.DRAWS):
            if len(kept) == DRAWS:
                break
            if (args := gen.args(names, types, reqs)) is None:
                continue
            if all(v is True for _, _, v in I._holds(p, ispec, args, None)):
                kept.append(args)
                for n, (lo, hi) in gen.spans.items() if len(kept) <= 10 else ():
                    i = names.index(n)
                    edges += [args[:i] + (v,) + args[i + 1:] for v in (lo - 1, lo, hi, hi + 1) if I.MIN <= v <= I.MAX]
            elif len(rejected) < DRAWS:
                rejected.append(args)
        gen = I._Draws(p, seed + 1, narrow=False)
        wide = [a for a in (gen.args(names, types, reqs) for _ in range(4 * DRAWS)) if a is not None]
    inputs = list({repr(a): a for a in kept + rejected + wide + edges}.values())
    results = outputs(t, port, frozen, ref, spec, kept)
    text, pre = clause_program(t)
    nreq, nens = len(reqs), len(I._clauses(ispec, "ensures"))
    cases = [(("requires", k), a, ()) for a in inputs for k in range(nreq)]
    cases += [(("ensures", k), a, r) for a, rs in zip(kept, results) for r in rs for k in range(nens)]
    calls = [{"fn": f"b17{kind}_{k}", "args": [enc(x) for x in a + tuple(r)], "n": 1} for (kind, k), a, r in cases]
    undecided = set()
    for _ in range(5):  # a function or clause Dafny can't compile can't decide anything
        outs = run(text, calls, 2.0, pre, undecided)
        if not outs or not isinstance(outs[0], tuple):
            break
        spans = items(text)
        bad = {it["name"] for line, _, _ in outs for it in spans if it["lines"][0] <= line <= it["lines"][1]}
        if not bad or bad <= undecided:
            return {"pass": False, "errors": [e[1] for e in outs][:5]}
        undecided |= bad
        for it in spans:
            if it["name"] in bad and it["body"] is not None:
                args = ", ".join(n for n, _ in params(it["head"], it["name"]))
                text = text.replace(f"\n{{\n{it['body']}\n}}", f"\n{{\n  {it['name']}({args})\n}}", 1)
    else:
        return {"pass": False, "errors": [e[1] for e in outs][:5]}
    dafny_side = {}
    for (key, a, r), o in zip(cases, outs):
        dafny_side[(key, repr(a), repr(r))] = verdict(o)
    reviewed, differ = REVIEWED.get(t["id"], {}), []
    for a in inputs:  # the requires in order, up to the first that doesn't hold
        b = [v for _, _, v in I.verdicts(frozen, name, a, None, 1)]
        d = [dafny_side[(("requires", k), repr(a), "()")] for k in range(nreq)]
        d = d[:next((k + 1 for k, v in enumerate(d) if v is not True), nreq)]
        if b != d:
            differ.append(("requires", a, b, d))
    for a, rs in zip(kept, results):
        for r in rs:
            b = [v for kind, _, v in I.verdicts(frozen, name, a, r, 1) if kind == "ensures"]
            d = [dafny_side[(("ensures", k), repr(a), repr(r))] for k in range(nens)]
            for k in range(nens):  # a clause's domain rests on the clauses before it, in either language
                if b[k] != d[k] and not ("undefined" in (b[k], d[k]) and not all(v is True for v in b[:k] + d[:k])):
                    differ.append((f"ensures {k}", a, b[k], d[k], r))
    unreviewed = [x for x in differ if not (x[0] in reviewed and "undecided" in (x[2], x[3]))]
    return {"pass": not unreviewed, "inputs": len(inputs), "kept": len(kept), "outputs": sum(map(len, results)),
            "undecided_in_dafny": sorted(undecided), "differ": len(differ),
            "first": [repr(x)[:300] for x in unreviewed[:3]]}


def check5(t, port, frozen, spec):
    name, sig = t["name"], items(t["signature"])[0]
    rets = [n for n, _ in params(sig["head"], "returns")]
    methods = []
    for c in P.trivial_defs(frozen, spec) or ():
        try:
            ret = syntax.parse(f"{port['frozen'].rstrip()[:-1]}\n  (def {name} (body (return {c}))))".encode(), 1).items[-1].items[2].items[1]
            expr = ", ".join(map(expression, ret.items[1:]))
        except (syntax.ParseError, IndexError):
            continue
        k = len(methods)
        methods.append(re.sub(rf"^method {name}\b", f"method {name}_trivial_{k}", t["signature"].strip()) +
                       f"\n{{\n  {', '.join(rets)} := {expr};\n}}\n")
    if not methods:
        return {"pass": False, "tried": None}
    base = PRELUDE + t["preamble"] + "\n"
    errs, _ = dafny("verify", base + "\n".join(methods), "--error-limit", "0", *h.DAFNY[2:])
    spans = items(base + "\n".join(methods))
    failed = {it["name"] for line, _, _ in errs for it in spans if it["lines"][0] <= line <= it["lines"][1]}
    if any(source != "Verifier" for _, _, source in errs):  # one that doesn't resolve stops the rest's verifying
        return {"pass": False, "tried": len(methods), "errors": [e[1] for e in errs if e[2] != "Verifier"][:5]}
    verifies = [m for k, m in enumerate(methods) if f"{name}_trivial_{k}" not in failed and not failing_seeds(base + m)]
    return {"pass": not verifies, "tried": len(methods), "verifies": verifies[:1]}


def expression(x):
    """A trivial def's result, a B17 value form, in Dafny."""
    if isinstance(x, syntax.Int):
        return str(x.value)
    if isinstance(x, syntax.Sym):
        return x.text
    head, args = x.items[0].text, [expression(a) for a in x.items[1:]]
    if head == "vec-new":
        return "[]"
    if head == "tuple":
        return f"({', '.join(args)})"
    return f"{head}({', '.join(args)})" if args else head


def entry(t, key, split):
    src, stem = t["port"].split("/")[1:]
    port = h.load_b17_task(h.POOL / src / f"{stem}.b17", 1, f"pool/{src}")
    frozen, ref = (syntax.parse(port[k].encode(), 1) for k in ("frozen", "solution"))
    spec = next(it for it in frozen.items[3:] if it.items[0].text == "spec")
    spec_sha = H.hashes(frozen, 1)[t["name"]][1]
    n = len(I._clauses(spec, "returns"))
    out = {"task": t["id"], "port": port["id"], "port_spec_sha256": spec_sha,
           "spec_sha256": h.sha(PRELUDE + t["preamble"] + t["signature"])}
    out[1] = check1(t, spec)
    bad = failing_seeds(PRELUDE + t["preamble"] + t["solution"])
    errs = dafny("verify", PRELUDE + t["preamble"] + t["solution"], *h.DAFNY[2:])[0] if bad else []
    out[2] = {"pass": not bad, "failing_seeds": bad, "errors": [f"line {line - PRELUDE.count(chr(10))}: {m}" for line, m, _ in errs][:5]}
    out[3] = check3(t, port, frozen, key, split, spec_sha, n)
    out[4] = check4(t, port, frozen, ref, spec)
    out[5] = check5(t, port, frozen, spec)
    out["enters"] = all(out[k]["pass"] for k in range(1, 6))
    return out


def main(argv):
    if argv[:1] == ["--try"]:
        out = entry(load(argv[1]), b"made-up key, not the secret", S.load())
        print(json.dumps(out))
        for k in range(1, 6):
            print(f"check {k}: {'pass' if out[k]['pass'] else 'FAIL'} {json.dumps(out[k])[:800]}")
        print("enters" if out["enters"] else "doesn't enter")
        return
    split, key = S.load(), S.secret()
    S.check_secret(key, split)
    entered = {json.loads(line)["task"] for line in (h.GYM / "pool.jsonl").read_text().splitlines() if json.loads(line)["enters"]}
    for path in sorted(DIR.glob("*/*.dfy")):
        t = load(path)
        if not argv or t["id"] in argv:
            out = entry(t, key, split)
            out["port_enters"] = t["port"] in entered
            out["enters"] = out["enters"] and out["port_enters"]
            print(json.dumps(out), flush=True)


if __name__ == "__main__":
    main(sys.argv[1:])
