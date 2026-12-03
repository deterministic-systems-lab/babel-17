"""Port vericoding's hardest integer-and-vector Dafny tasks into gym/tasks/vericoding/, and order
the rest for the pool (D127).

    git clone https://github.com/Beneficial-AI-Foundation/vericoding-benchmark <dir>
    uv run gym/import_vericoding.py <dir>                # the harness's tasks
    git -C <dir> checkout 387cd69996792d452ead7b0460f36ee4c5cdd148  # D127's commit, for the two below
    uv run gym/import_vericoding.py <dir> --order        # the pool's candidates, in D127's order
    uv run gym/import_vericoding.py <dir> --pool ID ...  # those tasks' Dafny sources, beside their ports

Selection uses vericoding's own results (nine 2025 models, eight on Verina's tasks): Dafny tasks with
one method, no vericoding QA issue, and only types B17-0 can also express (int, nat and bool, sequences
and arrays of those, and ghost multisets). The harness takes those solved by at least one model but by
at most a quarter of them. The solving
model's code becomes the reference solution. A task is kept only if that solution passes
this harness as is: no banned construct in it or in the frozen preamble (some preambles hold
helper methods whose body is `assume false`), and verified under our Dafny with ghost preambles.

The pool's candidates are the others from APPS, HumanEval and Verina, whose tasks all have a problem
statement or, for 32 of HumanEval's, a generated stub and a source ID naming the HumanEval problem,
solved by at least one model: lowest share of the models run solving first, then the
shorter spec, then the ID. A reviewer takes them in that order, skipping a task whose problem the
test set, the pool or an earlier task poses, and --pool writes the Dafny source of each one taken, with its whole description.
"""
import csv
import json
import re
import shutil
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

import harness
from import_algoveri import ghost, section

OUT = Path(__file__).resolve().parent / "tasks" / "vericoding"
# ponytail: a regex over the whole task, so a banned word in a comment also excludes it.
NOT_B17_0 = re.compile(r"\b(datatype|codatatype|class|trait|real|char|string|map|imap|set|iset|object"
                       r"|array2|array3|bv\d+|ORDINAL|iterator)\b|seq<\s*seq|<\s*T\b|\(\s*(int|nat|bool)\s*,")
MAX_SOLVED_SHARE = 0.25


POOL = Path(__file__).resolve().parent / "pool" / "vericoding"
POOL_SOURCES = ("apps", "humaneval", "verina")
POOL_COMMIT = "387cd69996792d452ead7b0460f36ee4c5cdd148"  # D127's order is of this commit's tasks


def tasks(src):
    """Each Dafny task with one method, no QA issue and only B17-0's types, with whether each model
    run on it solved it."""
    solved = defaultdict(dict)
    for r in csv.DictReader(open(src / "vericoding_results_v1.csv")):
        if r["Language"] == "dafny":
            solved[r["Task ID"]][r["LLM"]] = solved[r["Task ID"]].get(r["LLM"], False) or r["Success"] == "1"
    for line in open(src / "jsonl" / "dafny_tasks.jsonl"):
        t = json.loads(line)
        whole = "\n".join(t[s] for s in ("vc-preamble", "vc-helpers", "vc-spec", "vc-postamble"))
        if t["qa-issue"] in (0, "0") and t["vc-spec"].count("method ") == 1 and not NOT_B17_0.search(whole):
            yield t, solved.get(t["id"], {})


def write(src, t, by, commit, out, whole=False):
    """t as a task file in out: its intent, the description's first sentence or, if whole, all of it;
    its source, frozen preamble and signature, and the solving model's code. Returns the path, the
    preamble and the solution."""
    done = src / "vericoded" / f"{t['id']}_vericoded.dfy"
    done = done.read_text() if done.exists() else ""  # 29 of the pool's APPS candidates have none
    solution = "\n\n".join(p for p in (section(done, "vc-helpers"), section(done, "vc-spec"),
                                        section(done, "vc-code")) if p) or "// none in vericoding's repository"
    preamble = ghost("\n\n".join(t[s].strip() for s in ("vc-preamble", "vc-helpers", "vc-postamble")
                                 if t[s].strip()))
    first = t["vc-description"] if whole else re.split(r"(?<=\.)\s", t["vc-description"].strip(), maxsplit=1)[0]
    intent = " ".join(first.split()) or "(no description in the source)"
    path = out / f"{t['id']}.dfy"
    path.write_text(
        f"// intent: {intent}\n// difficulty: vericoding\n"
        f"// source: vericoding {commit[:12]} {t['id']} ({t['source']} {t['source-id']}; MIT),"
        f" solved by {sum(by.values())} of {len(by)} models\n"
        f"//== preamble\n{preamble}\n//== signature\n{t['vc-spec'].strip()}\n//== solution\n{solution}\n")
    return path, preamble, solution


def order(src):
    """The pool's candidates in D127's order, with each one's share solved and spec length."""
    rows = []
    for t, by in tasks(src):
        k = sum(by.values())
        if t["source"] in POOL_SOURCES and k and not (OUT / f"{t['id']}.dfy").exists():
            rows.append((k / len(by), len((t["vc-preamble"] + t["vc-helpers"] + t["vc-spec"]).strip()), t["id"], t, by))
    return sorted(rows, key=lambda r: r[:3])


def main(src, *args):
    src = Path(src)
    commit = subprocess.run(["git", "-C", str(src), "rev-parse", "HEAD"],
                            capture_output=True, text=True).stdout.strip()
    if args[:1] in (("--order",), ("--pool",)) and commit != POOL_COMMIT:
        sys.exit(f"{src} is at {commit}; D127's order is of {POOL_COMMIT}")
    if args[:1] == ("--order",):
        print(f"# vericoding {commit}")
        for share, size, tid, t, by in order(src):
            print(f"{tid} {t['source']} solved by {sum(by.values())} of {len(by)}, spec {size} characters")
        return
    if args[:1] == ("--pool",):
        chosen = {r[2]: r for r in order(src)}
        POOL.mkdir(parents=True, exist_ok=True)
        for tid in args[1:]:
            print(write(src, chosen[tid][3], chosen[tid][4], commit, POOL, whole=True)[0])
        return
    OUT.mkdir(parents=True, exist_ok=True)
    shutil.copy(src / "LICENSE", OUT / "LICENSE")
    ported, dropped = 0, []
    for t, by in tasks(src):
        k = sum(by.values())
        if not by or k == 0 or k / len(by) > MAX_SOLVED_SHARE:
            continue
        path, preamble, solution = write(src, t, by, commit, OUT)
        task = harness.load_task(path)
        stage = ("banned" if harness.violations(preamble) + harness.violations(solution)
                 else harness.verify(task, solution)[0])
        if stage != "verified":
            path.unlink()
            dropped.append(f"{t['id']} ({stage})")
            continue
        ported += 1
    print(f"ported {ported}; dropped {len(dropped)} that fail here: {', '.join(dropped)}")


if __name__ == "__main__":
    main(*sys.argv[1:])
