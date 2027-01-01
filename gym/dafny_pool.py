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
1. it resolves, with none of the harness's banned constructs, no item without a body, nothing in its
   preamble but data types, lemmas and ghost functions, the port's data types and ghost-fns, and the
   port's parameter names, domains and number of clauses;
2. its reference verifies under the canonical seed and SEEDS shuffled ones (D23);
3. compiled, the reference is right under the port's spec on each of the port's 25 held-out inputs,
   within a tenth of TIME;
4. the two specs agree, on D88's draws for the port from a seed that isn't the secret's: those its
   requires keep and those they reject, draws apart from D125's narrowing, draws with longer vectors
   and the spec's literals, and inputs on either side of a bound. Each requires clause, on each input, and each ensures clause, on each input the
   requires keep, for the outputs of the port's reference def and those a step from them, its
   mutants, and check 5's trivial defs, is true, false, undefined where it calls a function outside its requires or applies an
   operation outside its domain, or undecided, on both sides alike. Each language checks a clause's
   well-formedness assuming the clauses before it, so where one of those doesn't hold on both sides,
   a clause is compared only where both give it a value. Where either side can't decide, a
   comparison passes only once reviewed, in REVIEWED;
5. no trivial answer verifies: check 6's defs (D127), with the candidates Dafny adds, written in
   Dafny: a parameter stands for a value of its Dafny type, and the Dafny spec's integers are tried.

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
DRAWS = 100      # check 4's kept inputs, as D88 keeps, and at most as many rejected ones
EDGES = 1000     # check 4's inputs on either side of a bound, at most
CLAUSE = re.compile(r"\s+(requires|ensures|decreases|reads|modifies)\b")
KEYWORD = re.compile(r"\b(requires|ensures|decreases|reads|modifies)\b")
KINDS = {"function", "predicate", "lemma", "method", "datatype", "codatatype", "type", "newtype", "const", "class",
         "trait", "module", "import", "iterator"}
# Dafny 4.11's updated type inference, on every run: with it, i64 + 1 is an int, as in a B17 spec,
# where Dafny 4.0's inference makes it an i64 that must be in range.
REFRESH = "--type-system-refresh"
# Check 4's comparisons where a side can't decide, each read against the port's clause and found
# to say the same: task -> {"requires K" or "ensures K": why a side can't decide}.
SEQS = "a quantifier over every sequence, which Dafny can't compile"
REVIEWED = {
    "pool-dafny/algoveri/house_robber": {"ensures 1": SEQS, "ensures 2": SEQS},
    "pool-dafny/algoveri/jump_game": {"ensures 0": SEQS},
    "pool-dafny/algoveri/knapsack_01": {"ensures 1": SEQS, "ensures 2": SEQS},
    "pool-dafny/algoveri/longest_common_subsequence": {"ensures 0": "compiled, lcs_spec calls itself on two different "
                                                                    "pairs, over 2 s on long draws"},
    "pool-dafny/algoveri/longest_increasing_subsequence": {"ensures 1": SEQS, "ensures 2": SEQS},
    "pool-dafny/algoveri/segmenttree_build": {"ensures 0": "Dafny finds no bound for k in is_segment_tree's forall"},
    "pool-dafny/vericoding/DA0000": {"ensures 0": "compiled, valid_result checks every y up to x, over 2 s near 40000"},
    "pool-dafny/vericoding/DA0013": {"ensures 2": "Dafny finds no bound for i in an exists where j - i is the result"},
    "pool-dafny/vericoding/DA0016": {"ensures 1": "B17's interpreter runs out of depth on compute_position at 1000 days"},
    "pool-dafny/vericoding/DA0131": {"ensures 4": SEQS, "ensures 5": SEQS},
    "pool-dafny/vericoding/DA0134": {"ensures 0": "B17's interpreter runs out of steps on the forall over x for "
                                                  "results near 2k, k up to 10^6"},
    "pool-dafny/vericoding/DA0157": {"ensures 1": "B17's interpreter runs out of steps on the forall over x and y at n "
                                                  "near 3500"},
    "pool-dafny/vericoding/DA0244": {"ensures 1": SEQS, "ensures 2": SEQS},
    "pool-dafny/vericoding/DA0278": {"ensures 1": "compiled, ways has no memo, over 2 s for n near 100"},
    "pool-dafny/vericoding/DA0456": {"ensures 2": SEQS, "ensures 3": SEQS},
    "pool-dafny/vericoding/DA0476": dict.fromkeys(["ensures 1", "ensures 2"], "B17's interpreter runs out of depth on "
                                                  "calculate_deposit past 1000 years"),
    "pool-dafny/vericoding/DA0582": {"ensures 2": SEQS, "ensures 3": SEQS},
    "pool-dafny/vericoding/DA0609": {"ensures 1": "compiled, binomial calls itself on two different pairs, over 2 s "
                                                  "from k near 24"},
    "pool-dafny/vericoding/DA0662": {"ensures 1": SEQS, "ensures 2": SEQS},
    "pool-dafny/vericoding/DH0102": {"ensures 0": "B17's interpreter runs out of steps on the foralls over x to y for y "
                                                  "near 2^63"},
    "pool-dafny/vericoding/DH0108": {"requires 1": "B17's interpreter passes its bound on a product's size on the "
                                                   "factorials of a drawn n far past 20"},
    "pool-dafny/vericoding/DV0042": {"requires 1": SEQS, "ensures 1": SEQS, "ensures 2": SEQS},
    "pool-dafny/vericoding/DV0057": {"ensures 2": "B17's interpreter runs out of depth on ugly_below for results past "
                                                  "1000"},
}

DRIVER = r'''
import json, signal, sys, time
sys.path.append(sys.argv[1])  # last, so a module of the program's can't stand in for one of Python's
results = open(sys.argv[2], "w")  # not stdout, which the program may print to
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

arity = {f: getattr(D, attr(f)).__code__.co_argcount for f in req["pre"]}  # before unknown(*a) stands in for any
for f in req["undecided"]:  # first, so that a call outside its requires is still undefined
    def unknown(*a):
        raise Undecided
    setattr(D, attr(f), staticmethod(unknown))
for f, pre in req["pre"].items():  # no f(*a), which takes C stack at each level of a recursion, and crashes
    env = dict(f=getattr(D, attr(f)), pre=getattr(D, attr(pre)), Undefined=Undefined)
    xs = ", ".join(f"x{i}" for i in range(arity[f]))
    exec(f"def checked({xs}):\n    if not pre({xs}):\n        raise Undefined\n    return f({xs})", env)
    setattr(D, attr(f), staticmethod(env["checked"]))

def alarm(*_):
    raise Timeout
signal.signal(signal.SIGALRM, alarm)
for case in req["cases"]:
    fn, args = getattr(D, attr(case["fn"])), [dafny(a) for a in case["args"]]  # a failure here is the harness's
    t = time.perf_counter()
    signal.setitimer(signal.ITIMER_REAL, req["timeout"])
    try:
        r = fn(*args)
        out = {"ok": [b17(x) for x in (r if case["n"] > 1 else (r,))], "time": time.perf_counter() - t}
    except (Undefined, AttributeError, IndexError, KeyError, ZeroDivisionError):  # outside a function's or operation's domain
        out = {"undefined": True}
    except (Undecided, Timeout, RecursionError, MemoryError) as e:
        out = {"undecided": type(e).__name__}
    except Exception as e:
        out = {"error": f"{type(e).__name__}: {e}"[:200]}
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
    results.write(json.dumps(out) + "\n")
    results.flush()
'''


def load(path):
    """A Dafny task: its sections, its posed method's name, and its port's ID."""
    path = Path(path).resolve()
    parts = re.split(r"^//== (preamble|signature|solution)\n", path.read_text(), flags=re.M)
    sec = dict(zip(parts[1::2], parts[2::2]))
    return dict(id=f"pool-dafny/{path.parent.name}/{path.stem}", port=f"pool/{path.parent.name}/{path.stem}",
                name=re.match(r"method (\w+)", sec["signature"]).group(1), **sec)


def items(text):
    """Top-level items, by the layout, with line comments left out: each's kind, the modifiers before
    it, its name, its header up to its first clause, its clauses as (keyword, text), its body or None,
    and the lines it spans, from 1, and its body spans, from 0."""
    lines, out, k = [re.sub(r"//.*", "", x).rstrip() for x in text.split("\n")], [], 0
    while k < len(lines):
        if not lines[k] or lines[k][0] in " \t}":
            k += 1
            continue
        start, head, clauses = k, [lines[k]], []
        k += 1
        while k < len(lines) and (lines[k][:1] in (" ", "\t") or not lines[k] and k + 1 < len(lines) and lines[k + 1][:1] in (" ", "\t", "")):
            if m := CLAUSE.match(lines[k]):
                clauses.append([m.group(1), lines[k][m.end():].strip()])
            elif clauses:
                clauses[-1][1] += "\n" + lines[k]
            else:
                head.append(lines[k])
            k += 1
        body = at = None
        if k < len(lines) and lines[k] == "{":
            end = lines.index("}", k)
            body, at, k = "\n".join(lines[k + 1:end]), (k + 1, end), end + 1
        words = re.findall(r"\w+", re.sub(r"\{:[^}]*\}", " ", lines[start]))
        i = next((j for j, w in enumerate(words) if w in KINDS), len(words) - 1)
        out.append(dict(kind=words[i] if words else None, mods=words[:i], name=words[i + 1] if i + 1 < len(words) else None,
                        head="\n".join(head), clauses=[tuple(c) for c in clauses], body=body, body_at=at, lines=(start + 1, k)))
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
                out.append((n.strip(), re.sub(r"\s", "", t)))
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


def same_type(a, b):
    """Whether Dafny types a and b, without spaces, are the same, a finite set standing for an iset."""
    return re.sub(r"\biset<", "set<", a) == re.sub(r"\biset<", "set<", b)


def dafny(cmd, text, *opts, d=None):
    """Dafny's errors on text, as (line, message, source, its related locations as (line, column), column),
    and the closing status. A translation's Python lands in d/task-py."""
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
            at = v["location"]["range"]["start"]
            errs.append((at["line"], v["defaultFormatMessage"].split("\n")[0], v["source"],
                         tuple((r["location"]["range"]["start"]["line"], r["location"]["range"]["start"]["character"])
                               for r in v.get("relatedInformation") or ()), at["character"]))
        elif j.get("type") == "status":
            status = j["value"]
    if p.returncode and not errs and not re.search(r"(?<!\d)0 errors|did not attempt verification", status):  # a bad option, say
        errs.append((0, (p.stdout + p.stderr).strip()[-200:], "Dafny", (), 0))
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
        errs, _ = dafny("translate py", text, "--no-verify", "--allow-warnings", "--include-runtime", "-o", f"{d}/task", d=d)
        if errs:
            return errs
        (Path(d) / "drive.py").write_text(DRIVER)
        req = {"cases": cases, "timeout": timeout, "pre": pre or {}, "undecided": list(undecided)}
        try:
            p = subprocess.run([sys.executable, "-I", "-S", f"{d}/drive.py", f"{d}/task-py", f"{d}/results"], input=json.dumps(req),
                               capture_output=True, text=True,
                               timeout=min(60 + 2 * timeout * len(cases), 10**6))  # poll() takes at most 2^31 ms
            why = p.stderr.strip()[-200:]
        except subprocess.TimeoutExpired:
            why = "timed out"
        path = Path(d) / "results"
        outs = [json.loads(line) for line in path.read_text().splitlines()] if path.exists() else []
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


def check1(t, frozen, port_spec):
    pre, sig = items(t["preamble"]), items(t["signature"])
    problems = [f"{it['name']}: {' '.join(it['mods'] + [it['kind']])} in the preamble" for it in pre
                if (it["kind"], it["mods"]) not in (("datatype", []), ("lemma", []), ("function", ["ghost"]), ("predicate", ["ghost"]))]
    problems += [f"{it['name']} has no body" for it in items(t["preamble"] + t["solution"])
                 if it["kind"] in ("function", "predicate", "lemma", "method") and it["body"] is None]
    problems += [f"{it['name']}: a clause not on a line of its own" for it in pre + sig
                 if any(KEYWORD.search(x) for x in [it["head"]] + [c for _, c in it["clauses"]])]
    problems += ["a block comment" for k in ("preamble", "signature", "solution") if "/*" in t[k]][:1]
    words = re.findall(r"\w+", "\n".join(re.sub(r"//.*", "", x) for x in t["preamble"].split("\n")))
    problems += [f"{w} in the preamble" for i, w in enumerate(words) if w in KINDS - {"function", "predicate", "lemma", "datatype"}
                 or w in ("function", "predicate") and (i == 0 or words[i - 1] != "ghost")]
    problems += [f"{it['name']} has members" for it in pre if it["kind"] == "datatype" and it["body"] is not None]
    for k, its in (("preamble", pre), ("signature", sig)):
        covered = {n for it in its for n in range(it["lines"][0], it["lines"][1] + 1)}
        problems += [f"line {n} of the {k} is outside its items" for n, x in enumerate(t[k].split("\n"), 1)
                     if re.sub(r"//.*", "", x).strip() and n not in covered][:1]
    problems += h.violations(t["preamble"] + t["solution"])
    # the port's data types and ghost-fns, by name, as the preamble must say them
    want, have = {}, {}
    for it in frozen.items[3:]:
        n = it.items[1].text
        if it.items[0].text == "data":
            tps = [x.text for x in it.items[2].items]
            ctors = [c.items[0].text + (f"({','.join(f'{f.items[0].text}:{domain(f.items[1])}' for f in c.items[1:])})" if len(c.items) > 1 else "")
                     for c in it.items[3:]]
            want[n] = f"datatype{n}{'<' + ','.join(tps) + '>' if tps else ''}={'|'.join(ctors)}"
        elif it.items[0].text == "ghost-fn":
            want[n] = (tuple((q.items[0].text, domain(q.items[1])) for q in it.items[2].items), domain(it.items[3]))
    for it in pre:
        if it["kind"] == "datatype":
            have[it["name"]] = re.sub(r"\s", "", it["head"])
        elif it["kind"] in ("function", "predicate"):
            end = h.parenthesized(it["head"], it["head"].index("("))[1]
            ret = "bool" if it["kind"] == "predicate" else re.sub(r"[\s:]", "", it["head"][end:])
            have[it["name"]] = (tuple(params(it["head"], it["name"])), ret)
    for n in want.keys() | have.keys():
        a, b = want.get(n), have.get(n)
        if a is None or b is None or (a != b if isinstance(a, str) else
                                      len(a[0]) != len(b[0]) or not all(x == y or x[0] == y[0] and same_type(x[1], y[1]) for x, y in zip(a[0], b[0]))
                                      or not same_type(a[1], b[1])):
            problems.append(f"{n}: the port has {a}, the preamble {b}")
    if len(sig) != 1 or sig[0]["kind"] != "method" or not re.match(rf"method\s+{t['name']}\s*\(", sig[0]["head"]):
        problems.append("the signature isn't one method, with no type parameters")
    else:
        sec = {x.items[0].text: x.items[1:] for x in port_spec.items[2:]}
        for k in ("params", "returns"):
            want = [(q.items[0].text, domain(q.items[1])) for q in sec.get(k, ())]
            if params(sig[0]["head"], t["name"] if k == "params" else "returns") != want:
                problems.append(f"its {k} aren't the port's: {want}")
        for k in ("requires", "ensures"):
            n = sum(1 for c in sig[0]["clauses"] if c[0] == k)
            if n != len(sec.get(k, ())):
                problems.append(f"{n} {k} clauses, where the port has {len(sec.get(k, ()))}")
    flat = lambda it: (re.sub(r"\s+", " ", it["head"]).strip(), [(k, re.sub(r"\s+", " ", c).strip()) for k, c in it["clauses"]])
    posed = [it for it in items(t["solution"]) if it["name"] == t["name"]]
    if len(sig) != 1 or len(posed) != 1 or posed[0]["body"] is None or flat(posed[0]) != flat(sig[0]):
        problems.append("the solution doesn't hold one method under the signature, with a body")
    errs, _ = dafny("translate py", PRELUDE + t["preamble"] + t["solution"], "--no-verify", "-o", "task")  # resolves it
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
    wrong = sum("ok" not in o or any(v is not True for kind, _, v in I.verdicts(frozen, t["name"], args, tuple(map(dec, o["ok"])), 1, R.STEPS)
                                     if kind == "ensures") for (args, _), o in zip(cases, outs))
    times = [o["time"] for o in outs if "ok" in o]
    slow = sum(x > TIME / 10 for x in times)
    return {"pass": not wrong and not slow, "inputs": len(cases), "wrong": wrong, "slow": slow,
            "max_time": round(max(times, default=0), 3), "python": sys.version.split()[0]}


def clause_program(t):
    """Text for check 4: the prelude's and preamble's functions compiled, each function's requires as a
    predicate, and each of the posed method's clauses as a predicate; and which predicate checks which
    function's requires."""
    text = re.sub(r"^ghost\s+(function|predicate)", r"\1", PRELUDE + t["preamble"], flags=re.M)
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


def outputs(t, port, frozen, ref, spec, inputs):
    """For each input, the distinct results of the port's reference def and those a step from them,
    of its mutants, and of check 6's trivial defs with the candidates Dafny adds. A mutant that runs
    out on one input isn't run on the rest."""
    name, mods = t["name"], [(ref, R.STEPS)]
    k = next(j for j, it in enumerate(ref.items) if j > 2 and it.items[0].text == "def" and it.items[1].text == name)
    lemmas = {it.items[1].text for it in ref.items[3:] + G.CORE.items[3:] if it.items[0].text == "lemma"}
    for path, new in W._mutations(ref.items[k], lemmas):
        try:
            m = syntax.parse(syntax.canonical(syntax.Form(ref.items[:k] + (W._put(ref.items[k], path, new),) + ref.items[k + 1:])), 1)
            C.types(m, 1)
        except (syntax.ParseError, ValueError):
            continue
        mods.append((m, R.STEPS))
    for c in P.trivial_defs(frozen, spec, **extra(t)) or ():
        try:  # not checked for types: a Dafny candidate may return a parameter of another B17 type
            mods.append((syntax.parse(f"{port['frozen'].rstrip()[:-1]}\n  (def {name} (body (return {c}))))".encode(), 1), I.FUEL))
        except syntax.ParseError:
            continue
    out = []
    for args in inputs:
        seen = {}
        for m, fuel in list(mods):
            r = I.run(m, name, args, fuel=fuel, subset=1)
            if isinstance(r, I.Ok):
                for x in [r.results] + (nearby(r.results) if m is ref else []):
                    seen.setdefault(repr(x), x)
            elif isinstance(r, I.Limit) and m is not ref:  # likely never ends, on any input
                mods.remove((m, fuel))
        out.append(list(seen.values()))
    return out


def nearby(results):
    """Results a step from results: an integer one off, a bool flipped, a vector one shorter or longer,
    one of its first 8 integers one off or its next's, or a vector of bools with one flipped, or all
    the same."""
    out = []
    for i, v in enumerate(results):
        alts = [not v] if isinstance(v, bool) else [v - 1, v + 1] if isinstance(v, int) else []
        if isinstance(v, tuple) and v:
            alts += [v[:-1], v + v[-1:]]
            alts += [v[:j] + (x,) + v[j + 1:] for j in range(min(len(v), 8)) if type(v[j]) is int
                     for x in (v[j] - 1, v[j] + 1, v[(j + 1) % len(v)]) if x != v[j]]
            if all(type(x) is bool for x in v):
                alts += [v[:j] + (not v[j],) + v[j + 1:] for j in range(len(v))] + [(True,) * len(v), (False,) * len(v)]
        out += [results[:i] + (a,) + results[i + 1:] for a in alts
                if not isinstance(a, int) or isinstance(a, bool) or I.MIN <= a <= I.MAX]
    return [r for r in out if all(I.MIN <= x <= I.MAX for v in r if isinstance(v, tuple) for x in v if type(x) is int)]


def extra(t):
    """What Dafny adds to check 6's candidates: a parameter stands for a value of its Dafny type, and the
    Dafny spec's own integers are tried."""
    found = re.findall(r"(?<![\w.])(0x[0-9A-Fa-f_]+|\d[\d_]*)(?![\w.])", "\n".join(c for _, c in items(t["signature"])[0]["clauses"]))
    ints = {int(x.replace("_", ""), 16 if x.startswith("0x") else 10) for x in found}
    return {"same": lambda a, b: domain(a) == domain(b), "ints": sorted(v for v in ints | {-v for v in ints} if I.MIN <= v <= I.MAX)}


class Long(I._Draws):
    """D88's draws, with vectors up to 64 long rather than 8, and an integer one of lits, or one off,
    half the time."""

    def __init__(self, program, seed, lits):
        super().__init__(program, seed)
        self.lits = sorted({c + d for c in lits for d in (-1, 0, 1) if I.MIN <= c + d <= I.MAX})

    def value(self, t, depth=0):
        if t[0] in ("vec", "slice"):
            return tuple(self.value(t[1], depth) for _ in range(self.below(65)))
        if t[0] == "i64" and self.lits and self.below(2):
            return self.lits[self.below(len(self.lits))]
        return super().value(t, depth)


def edges(args, names, types, spans, lits):
    """Inputs like args with one i64 parameter on either side of a bound: one the draw narrowed, a
    literal of the requires, or another parameter plus or minus one."""
    out = []
    for i, (n, ty) in enumerate(zip(names, types)):
        if ty != ("i64",):
            continue
        vals = {v for lo, hi in [spans[n]] for v in (lo - 1, lo, hi, hi + 1)} if n in spans else set()
        vals |= {c + d for c in lits for d in (-1, 0, 1)}
        vals |= {args[j] + s * c + d for j, u in enumerate(types) if u == ("i64",) and j != i
                 for c in lits | {0} for s in (1, -1) for d in (-1, 0, 1)}
        out += [args[:i] + (v,) + args[i + 1:] for v in sorted(vals) if I.MIN <= v <= I.MAX]
    return out


def check4(t, port, frozen, ref, spec, spec_sha):
    name, p, ispec = t["name"], I._Program(frozen, 1), I._spec(frozen, t["name"])
    ps = I._clauses(ispec, "params")
    names, types, reqs = I._names(ps), [I._ground(x, {}) for x in I._types(ps)], I._clauses(ispec, "requires")
    def ints(xs):
        out, todo = set(), list(xs)
        while todo:
            x = todo.pop()
            if isinstance(x, syntax.Int):
                out.add(x.value)
            elif isinstance(x, syntax.Form):
                todo.extend(x.items)
        return out
    lits, every = ints(reqs), ints(frozen.items[3:])  # the requires', and every literal the port's spec reaches
    seed = int(spec_sha.split(":")[-1][:16], 16)  # from the spec, as D88's are, but not from the secret
    kept, rejected, near = [], [], []
    with I._deep(I.DEPTH):
        gen = I._Draws(p, seed)
        for _ in range(I.DRAWS):
            if len(kept) == DRAWS:
                break
            if (args := gen.args(names, types, reqs)) is None:
                continue
            if all(v is True for _, _, v in I._holds(p, ispec, args, None)):
                kept.append(args)
                if len(near) < EDGES:
                    near += edges(args, names, types, gen.spans, lits)
            elif len(rejected) < DRAWS:
                rejected.append(args)
        gen = I._Draws(p, seed + 1, narrow=False)
        wide = [a for a in (gen.args(names, types, reqs) for _ in range(4 * DRAWS)) if a is not None]
        gen = Long(p, seed + 2, every)
        wide += [a for a in (gen.args(names, types, reqs) for _ in range(2 * DRAWS)) if a is not None]
    inputs = list({repr(a): a for a in kept + rejected + wide + near[:EDGES]}.values())
    b17 = {repr(a): [v for _, _, v in I.verdicts(frozen, name, a, None, 1, R.STEPS)] for a in inputs}
    valid = [a for a in inputs if all(v is True for v in b17[repr(a)])]
    results = outputs(t, port, frozen, ref, spec, valid)
    text, pre = clause_program(t)
    nreq, nens = len(reqs), len(I._clauses(ispec, "ensures"))
    cases = [(("requires", k), a, ()) for a in inputs for k in range(nreq)]
    cases += [(("ensures", k), a, r) for a, rs in zip(valid, results) for r in rs for k in range(nens)]
    calls = [{"fn": f"b17{kind}_{k}", "args": [enc(x) for x in a + tuple(r)], "n": 1} for (kind, k), a, r in cases]
    undecided = set()
    for _ in range(5):  # a function or clause Dafny can't compile can't decide anything
        outs = run(text, calls, 2.0, pre, undecided)
        if not outs or not isinstance(outs[0], tuple):
            break
        spans = items(text)
        bad = {it["name"] for line, *_ in outs for it in spans if it["lines"][0] <= line <= it["lines"][1]}
        if not bad or bad <= undecided:
            return {"pass": False, "errors": [e[1] for e in outs][:5]}
        undecided |= bad
        lines = text.split("\n")
        for it in sorted(spans, key=lambda it: -it["lines"][0]):  # from the bottom, so the lines above stay put
            if it["name"] in bad and it["body"] is not None:
                args = ", ".join(n for n, _ in params(it["head"], it["name"]))
                lines[slice(*it["body_at"])] = [f"  {it['name']}({args})"]
        text = "\n".join(lines)
    else:
        return {"pass": False, "errors": [e[1] for e in outs][:5]}
    dafny_side = {(key, repr(a), repr(r)): verdict(o) for (key, a, r), o in zip(cases, outs)}
    errors = [o["error"] for o in outs if "error" in o]  # the harness's, whatever the clauses before
    differ = []
    # A clause's domain rests on the clauses before it, in either language, so where one of those doesn't
    # hold on both sides, a clause is compared only where both sides give it a value.
    for a in inputs:
        b, d = b17[repr(a)], [dafny_side[(("requires", k), repr(a), "()")] for k in range(nreq)]
        differ += [(f"requires {k}", a, b[k], d[k]) for k in range(nreq) if b[k] != d[k] or "undecided" in (b[k], d[k])
                   if all(v is True for v in b[:k] + d[:k]) or {type(b[k]), type(d[k])} == {bool}]
    for a, rs in zip(valid, results):
        for r in rs:
            b = [v for kind, _, v in I.verdicts(frozen, name, a, r, 1, R.STEPS) if kind == "ensures"]
            d = [dafny_side[(("ensures", k), repr(a), repr(r))] for k in range(nens)]
            differ += [(f"ensures {k}", a, b[k], d[k], r) for k in range(nens) if b[k] != d[k] or "undecided" in (b[k], d[k])
                       if all(v is True for v in b[:k] + d[:k]) or {type(b[k]), type(d[k])} == {bool}]
    reviewed = REVIEWED.get(t["id"], {})
    unreviewed = [x for x in differ if not (x[0] in reviewed and "undecided" in (x[2], x[3]))]
    return {"pass": not unreviewed and not errors, "inputs": len(inputs), "valid": len(valid), "outputs": sum(map(len, results)),
            "undecided_in_dafny": sorted(undecided), "differ": len(differ), "errors": errors[:3],
            "first": [repr(x)[:300] for x in unreviewed[:3]]}


def check5(t, port, frozen, spec):
    name, sig = t["name"], items(t["signature"])[0]
    rets = [n for n, _ in params(sig["head"], "returns")]
    methods = []
    for c in P.trivial_defs(frozen, spec, **extra(t)) or ():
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
    failed = {it["name"] for line, *_ in errs for it in spans if it["lines"][0] <= line <= it["lines"][1]}
    if any(e[2] != "Verifier" for e in errs):  # one that doesn't resolve stops the rest's verifying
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
    out[1] = check1(t, frozen, spec)
    bad = failing_seeds(PRELUDE + t["preamble"] + t["solution"])
    errs = dafny("verify", PRELUDE + t["preamble"] + t["solution"], *h.DAFNY[2:])[0] if bad else []
    out[2] = {"pass": not bad, "failing_seeds": bad, "errors": [f"line {line - PRELUDE.count(chr(10))}: {m}" for line, m, *_ in errs][:5]}
    out[3] = check3(t, port, frozen, key, split, spec_sha, n)
    out[4] = check4(t, port, frozen, ref, spec, spec_sha)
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
