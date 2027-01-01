"""D128's reward: what a Dafny reply to one of D31's tasks earns, D123's table with Dafny's verdicts.

score() gives the highest tier the reply reaches:

    0.05  it parses
    0.20  under the task's signature, it resolves, with none of the harness's banned constructs or
          attributes, no method, function or lemma without a body, and nothing dafny audit reports
    <0.50 0.20, plus 0.30 times the share of parts that count, below
    0.80  it verifies under the canonical seed and SEEDS shuffled ones, as D23's goals are
    0.90  verified, and compiled, right on each of the port's 25 held-out inputs within TIME seconds

The reply is read as Dafny's parser reads it, printed in Dafny's own layout, a statement or clause a
line, with each body's braces alone on lines of their own. After the prelude and the task's preamble,
the task's signature, requires and ensures take the place of the posed method's, which keeps its own
decreases, as B17 adds a reply's def to the frozen module (D98).

The parts are the task's ensures clauses and, as one more, the reply's other goals. Dafny proves a goal
after a failed one by assuming it, so each round verifies under every seed and drops every failure it
can, keeping each line where it was:
- a proof statement: an assert, a calc, a forall with an ensures and no assignment, a call to a lemma
  or ghost method that binds no variable, or a ghost :|, whose variable keeps its type but loses its
  condition;
- a loop invariant;
- a helper's ensures clause, and the helper's other ensures with it;
- a task's ensures clause.
A failure takes the class of the innermost of these it's in, a failed postcondition the class of its
clause. One in none of them, or whose message isn't a goal's (GOALS), costs every part. After ROUNDS
rounds, every proof statement and loop invariant of the reply's that's left is dropped, and it's
verified once more. A part counts when its clause is still there and the last verification has no
error; the reply's other goals count when nothing of the reply's was dropped.

On the right tier, the reply runs compiled to Python on the port's held-out inputs, the B17 task's,
and is judged as a B17 reply is: by the port's spec in B17's interpreter. A wrong result or a runtime
error on any input scores 0. Otherwise running out of time or stack, a clause the interpreter can't
decide, or a reply that doesn't compile keep 0.80. Each is recorded for triage.
"""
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
VERSION, SOLVER = "4.11.0", "Z3 version 5.3.2 - 64 bit"
ROUNDS = 5
DECL = re.compile(r"( *)((?:ghost|static|opaque|twostate|least|greatest)\s+)*(method|lemma|function|predicate|constructor)\s+"
                  r"(?:\{:[^}]*\}\s*)*([\w'?]+)")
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


def splice(t, reply):
    """The program a reply is checked as, or None where the reply has no top-level method of the posed
    name with a body, or more than one."""
    lines = reply.split("\n")
    at = [k for k, x in enumerate(lines) if re.match(rf"method\s+(\{{:[^}}]*\}}\s*)*{t['name']}\s*[(<]", x)]
    if len(at) != 1 or (b := body(lines, at[0])) is None:
        return None
    keep = [x for kind, a, z in clauses(lines, at[0], b[0]) if kind == "decreases" for x in lines[a:z + 1]]
    return D.PRELUDE + t["preamble"] + "\n".join(lines[:at[0]] + t["signature"].rstrip("\n").split("\n") + keep + lines[b[0]:])


def clauses(lines, k, end):
    """The clauses of the declaration at line k, whose header ends before line end: (keyword, first line, last)."""
    out, n = [], indent(lines[k]) + 2
    for j in range(k + 1, end):
        if indent(lines[j]) == n and (m := re.match(r" *(requires|ensures|decreases|modifies|reads)\b", lines[j])):
            out.append([m.group(1), j, j])
        elif out and lines[j].strip():
            out[-1][2] = j
    return out


def model(lines, off, name):
    """What a failure in the reply, from line off, can take its class from, each as (first line, last line),
    from 0: the posed method's ensures clauses, in order; each helper's ensures, by its line; the proof
    statements, with their kinds; and the loop invariants."""
    lemmas = {m.group(4) for x in lines if (m := DECL.match(x)) and (m.group(3) == "lemma" or m.group(2) and "ghost" in m.group(2))}
    task, helpers, stmts, invs = [], {}, [], []
    for k in range(off, len(lines)):
        if not (m := DECL.match(lines[k])) or (b := body(lines, k)) is None:
            continue
        spans = [(a, z) for kind, a, z in clauses(lines, k, b[0]) if kind == "ensures"]
        if m.group(1) == "" and m.group(3) == "method" and m.group(4) == name:
            task = spans
        elif spans:
            helpers[k] = spans
        if m.group(3) in ("function", "predicate"):
            continue
        ghost = m.group(3) == "lemma" or bool(m.group(2) and "ghost" in m.group(2))
        for j in range(b[0] + 1, b[1]):
            s = lines[j].strip()
            if not s or s[0] in "{}":
                continue
            n, e = indent(lines[j]), j
            for q in range(j + 1, b[1]):
                if not lines[q].strip():
                    continue
                if indent(lines[q]) > n or indent(lines[q]) == n and lines[q].strip()[0] in "{}":
                    e = q
                else:
                    break
            text = "\n".join(lines[j:e + 1])
            kind = ("assert" if re.match(r"assert\b", s) else "calc" if re.match(r"calc\b", s) else
                    "forall" if re.match(r"forall\b", s) and ":=" not in text and
                    any(re.match(" " * (n + 2) + r"ensures\b", x) for x in lines[j + 1:e + 1]) else
                    "call" if (c := re.fullmatch(r"([\w'?.]+)(?:<.*>)?\(.*\);", s)) and c.group(1).split(".")[-1] in lemmas else
                    "such" if ":|" in text and (s.startswith("ghost var") or s.startswith("var") and
                                                (ghost or any(a < j <= z for a, z, _ in stmts))) else
                    "invariant" if re.match(r"invariant\b", s) else None)
            if kind == "invariant":
                invs.append((j, j))
            elif kind:
                stmts.append((j, e, kind))
    return task, helpers, stmts, invs


def owner(m, e):
    """What the failure e takes its class from: ("task", k), ("helper", line), ("stmt", (first, last, kind))
    or ("invariant", line); None if it costs every part."""
    line, message, source, related = e
    if source != "Verifier" or not GOALS.search(message):
        return None
    task, helpers, stmts, invs = m
    post = message.startswith("a postcondition could not be proved")  # at a return path: its clause is what failed
    at = [x - 1 for x in (related if post else (line,))]
    found = [(a, ("task", k)) for k, (a, z) in enumerate(task) for x in at if a <= x <= z]
    found += [(a, ("helper", k)) for k, spans in helpers.items() for a, z in spans for x in at if a <= x <= z]
    if post:
        return found[0][1] if found else None
    found += [(a, ("stmt", (a, z, kind))) for a, z, kind in stmts if a <= line - 1 <= z]
    found += [(a, ("invariant", a)) for a, _ in invs if a == line - 1]
    return max(found, key=lambda f: f[0])[1] if found else None


def drop(lines, m, what):
    """Drops what from lines, in place, keeping every line where it was."""
    kind, key = what
    spans = [m[0][key]] if kind == "task" else m[1][key] if kind == "helper" else [key[:2]] if kind == "stmt" else [(key, key)]
    for a, z in spans:
        lead = " " * indent(lines[a])
        if kind == "stmt" and key[2] == "such":
            text = "\n".join(lines[a:z + 1])
            i, j = text.index(":|"), text.rindex(";")
            lines[a:z + 1] = (text[:i + 2] + " true || (" + text[i + 2:j].strip(" ") + ")" + text[j:]).split("\n")
            continue
        first = (f"{lead}ensures true" if kind in ("task", "helper") else f"{lead}invariant true" if kind == "invariant" else
                 lead + "assert " + (re.match(r" *assert\s+(?:\{:[^}]*\}\s*)*([\w'?]+\s*:(?![:|=]))?", lines[a]).group(1) or "") + "true;"
                 if key[2] == "assert" else "")
        lines[a:z + 1] = [first] + [""] * (z - a)


def verify(text):
    """Dafny's errors on text under the canonical seed and SEEDS shuffled ones, each error once."""
    def run(seed):
        try:
            errs, status = D.dafny("verify", text, "--error-limit", "0", *h.DAFNY[2:],
                                   *([] if seed is None else ["--boogie", f"/randomSeed:{seed}"]))
        except subprocess.TimeoutExpired:
            return [(0, "timed out", "Dafny", ())]
        return errs or ([] if re.search(r"verified, 0 errors\s*$", status) else [(0, status.strip()[-200:], "Dafny", ())])
    with ThreadPoolExecutor(4) as ex:
        return sorted({e for errs in ex.map(run, [None, *range(1, D.SEEDS + 1)]) for e in errs})


def parts(t, text, errs):
    """Whether each part counts, the task's ensures clauses in order and then the reply's other goals, and
    how many times the reply was verified."""
    lines, off = text.split("\n"), (D.PRELUDE + t["preamble"]).count("\n")
    gone, mine, runs = set(), False, 1
    for k in range(ROUNDS):
        if k:
            errs, runs = verify("\n".join(lines)), runs + 1
        if not errs:
            break
        m = model(lines, off, t["name"])
        found = {owner(m, e) for e in errs}
        if None in found:  # a failure that costs every part
            break
        for what in sorted(found, key=lambda w: -w[1][0] if w[0] == "stmt" else 0):  # a statement inside another first
            drop(lines, m, what)
            gone |= {what[1]} if what[0] == "task" else set()
            mine |= what[0] != "task"
    else:
        m = model(lines, off, t["name"])
        for a, z, kind in sorted(m[2], reverse=True):
            drop(lines, m, ("stmt", (a, z, kind)))
        for a, _ in m[3]:
            drop(lines, m, ("invariant", a))
        mine |= bool(m[2] or m[3])
        errs, runs = verify("\n".join(lines)), runs + 1
    n = len(model(lines, off, t["name"])[0])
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
    if found != (VERSION, SOLVER):
        raise RuntimeError(f"Dafny and its solver are {found}, not the pinned {(VERSION, SOLVER)}")
    src, stem = t["port"].split("/")[1:]
    port = h.load_b17_task(h.POOL / src / f"{stem}.b17", 1, f"pool/{src}")
    frozen = syntax.parse(port["frozen"].encode(), 1)
    spec_sha = H.hashes(frozen, 1)[t["name"]][1]
    cases = R.inputs(port, frozen, key, spec_sha, split, pool=True)  # drawn before the reply is read
    out = {"task": t["id"], "port": port["id"], "reply_sha256": None if code is None else h.sha(code),
           "port_spec_sha256": spec_sha, "spec_sha256": h.sha(D.PRELUDE + t["preamble"] + t["signature"]),
           "inputs_sha256": h.sha(repr([R.a.py(args) for args, _ in cases])),
           "verifier": {"dafny": VERSION, "solver": SOLVER, "seeds": D.SEEDS, "resource_limit": h.RESOURCE_LIMIT,
                        "options": [D.REFRESH, *h.DAFNY[2:]]},
           "target": f"python {platform.python_version()}",
           "machine": f"{platform.platform()} {platform.machine()}, {os.cpu_count()} cores"}
    reply = None if code is None else printed(code)
    if reply is None:
        return out | {"reward": 0.0}
    text = splice(t, reply)
    bodyless = [m.group(4) for k, x in enumerate(reply.split("\n")) if (m := DECL.match(x)) and body(reply.split("\n"), k) is None]
    if text is None or h.violations(code) or bodyless:
        return out | {"reward": 0.05}
    with tempfile.TemporaryDirectory() as d:
        Path(d, "task.dfy").write_text(text)
        p = subprocess.run(["dafny", "audit", D.REFRESH, "task.dfy"], capture_output=True, text=True, timeout=600, cwd=d)
    if p.returncode or not re.search(r"completed with 0 findings", p.stdout):  # it doesn't resolve, or has an axiom
        return out | {"reward": 0.05}
    if errs := verify(text):
        counts, runs = parts(t, text, errs)
        return out | {"reward": 0.20 + 0.30 * sum(counts) / len(counts), "parts": counts, "verifications": runs}
    n = len(I._clauses(next(it for it in frozen.items[3:] if it.items[0].text == "spec" and it.items[1].text == t["name"]), "returns"))
    wrong, times = triage(t, frozen, text, cases, n)
    return out | {"reward": 0.0 if any(w[1] == "discrepancy" for w in wrong) else 0.80 if wrong else 0.90, "triage": wrong,
                  "times": times}
