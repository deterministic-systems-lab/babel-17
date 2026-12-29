# Babel-17 roadmap

Where the project stands, and what comes next. This is the state as of 2026-11-25.

**How the plan works:**
- **The goal:** an all-purpose language for agents to write, from services and pipelines to user interfaces and machine learning, with each module held to the verification level its spec supports, from typed and memory-safe to proved correct (D64). The phases build toward it from a small verified core.
- **Two tracks:** the phases build the toolchain, and the language grows alongside them in subsets, from B17-0 to B17-1 and on (D65). See [How the language grows](#how-the-language-grows).
- **Phases, ordered by risk:** Babel-17 is built in five phases, ordered by risk rather than by date.
- **Gates:** each phase ends at a gate, and the next phase doesn't start until that gate passes.
- **Benchmarks:** they steer the design, by showing which features help agents and which only cost tokens. They don't decide whether the language gets built (D14).
- **Records:**
  - Decisions are numbered in [DECISIONS.md](../DECISIONS.md).
  - Evidence for every step is in [ACTIVITY.md](../ACTIVITY.md).
  - The full design spec is kept outside this repo.

## The phases

| Phase | What it builds | Gate to leave it |
|---|---|---|
| **0. Core semantics** | B17-0's written semantics and accept/reject suite (WP1a); the canonical form and content hashes (WP2); the reference interpreter (WP15); the baseline harness (WP17) | WP1a is frozen, WP2's round-trip tests pass, and WP15 passes its conformance tests (D16) |
| **1. Embedded MVP** | The checker, spec language, verifier, agent diagnostics, a backend that emits safe Rust, the agent manual, the core spec library and benchmark ports; B17-1, the second language subset (D65) | B17-1 is frozen, and every ported benchmark task, B17-1's included, verifies end to end and runs as emitted Rust (D18, D65) |
| **2. Training loop** | The training environment (`b17c gym`), and a model trained in it | A gym-trained model beats off-the-shelf models writing Dafny or Verus on held-out tasks. It must also beat the same base model trained on Dafny with equal compute (D31). |
| **3. Native backend** | A native backend whose every lowering pass is checked by translation validation; the package registry; a Rust rewrite of `b17c`, shipped as one binary (D10, D19) | Verified Babel-17 matches hand-written Rust on a benchmark suite |
| **4. Optimizer and ecosystem** | An ML optimizer behind a translation validator, superoptimization, FFI and a first production service | — |

**What decisions have changed in the original plan:**
- **The Lean proof moves later (D16).** The original Phase 0 gate required type soundness proven in Lean 4. That proof is now WP1b and comes after the Phase 2 gate. Until then, verdicts rest on the solver, and the trusted base report says so (D24, D25).
- **No elaborator yet (D33).** B17-0's canonical S-expression form is also its core language. WP3 is a checker, not an elaborator, until a richer surface syntax exists.
- **Python first (D19).** `b17c` stays a Python prototype until Phase 3, so distribution (WP9) waits for the Rust rewrite.
- **Manifest and lockfile (D26).** Their schemas move into Phase 0 under WP2, and the registry stays in Phase 3 (WP13).

## Where we are: Phase 1's gate has passed

### The Phase 1 gate

The owner declared it passed on 2026-11-06, so Phase 2 begins. The Phase 1 work that isn't part of the gate goes on, listed [below](#phase-1-work-outside-the-gate).

| Gate item | State |
|---|---|
| **B17-1 frozen** | Done. Version 1.0 and its suite froze on 2026-10-30 under D44, and D113, D114, D125 and D126 amended it to version 1.4. |
| **Every ported task verifies end to end** | Done. On 2026-11-06, from an empty cache, all 5,716 goals of the 35 accept programs, B17-0's 20 seed ports and B17-1's 15 AlgoVeri ports, proved under 10 shuffled seeds (D23). `coin_change`'s proof needed a fix first ([below](#recent-and-current-work)), and `test_verify.py` now checks all 35. |
| **Every ported task runs as emitted Rust** | Done. On the self-checks' 154 inputs, each binary printed what the interpreter prints, and each checked run was ok with the expected results. |

### The Phase 0 gate

All three items held, so Phase 1 began on 2026-10-28. Two pieces of Phase 0 that aren't part of the gate are still open, listed [below](#phase-0-work-outside-the-gate).

| Gate item | State |
|---|---|
| **WP1a frozen** | Done. B17-0 v1.0 ([b17-0.md](b17-0.md)) and the 50-program [suite](../suite/) froze on 2026-10-28 under D44, once WP3's checker agreed with every tier 0 label. D107 amended B17-0 to v1.1 on 2026-10-29, loosening only its subtyping, and D114 to v1.2 on 2026-11-02, giving `push` a goal on its vector's length. D66–D78, the readings the checker settled, are written into `b17-0.md`. |
| **WP2's round-trip tests pass** | Done. The parser and canonical printer round-trip the whole suite. The hasher's golden file reproduces on Linux CI, so content hashes match across machines (D46). |
| **WP15 passes its conformance tests** | Done. The interpreter is merged (PR #2) and passes WP1a's conformance tests. |

### Recent and current work
- **WP3, the tier 0 checker,** is merged (PR #15): `b17c/check.py`.
  - **It agrees with every label** of the 50-program suite: the 20 accept programs and 9 proof rejects pass tier 0, and each of the other 21 rejects fails with exactly its code, one of them at the parser.
  - **D66–D78** record the readings it settled where §2–§9 were silent, such as block scoping, which types are well formed, and where a borrow may appear. They're accepted and written into `b17-0.md`.
  - **Review:** a Codex bug hunt ran 29,694 random modules through it with no crash, and found 4 bugs, all fixed. Two were false accepts, one a false reject and one a wrong code.
- **Proof labels, checked mechanically.** WP5's goal generator, `b17c/goals.py`, runs the suite through Z3 under 10 shuffled seeds (D23).
  - **Proof rejects:** all 9 `E-PROOF-*` programs fail exactly their labelled goal.
  - **Accept programs:** all 20 prove every goal under every seed, with no hints. Before D60, four didn't, or did only by luck.
- **Baselines (WP17).**
  - Claude, Codex, Gemini and Grok each verified all 60 seed attempts in Dafny.
  - On AlgoVeri, Claude verified 64 of 66 tasks and Codex 60 of 66.
  - On the hard run, 65 AlgoVeri and 28 vericoding tasks, Claude verified 92 of 93, Codex 90 and Grok all 49 it finished before its balance ran out.
  - Claude's only failure, `rod_cutting`, has a spec no program can satisfy, so it's removed. Every set is near the ceiling, vericoding's included.
- **M3's first run** (`20261029T232328Z-claude-codex`): the seed tasks in B17-0, 3 samples each. Claude verified 59 of 60 and Codex 55, against 120 of 120 each in Dafny's two seed runs. Every verdict reproduced.
  - **Every failure is on `insertion_sort` or `partition`.** The verifier knows how `set-idx` changes a vector's multiset, so a swap keeps it with no proof, but the manual didn't say so. The round-1 passes relied on it, and the failures tried to prove it themselves.
  - **What stopped them:** for Codex, multisets of `int` and `i64` not comparing (D70), which got 26 of its 104 calls rejected, and swap lemmas it couldn't prove. For Claude, a gap in the encoding: equal sequences don't give equal multisets.
  - **Tokens:** the manual then added about 11k input tokens to each of Claude's calls and 8k to Codex's. On the 18 other tasks, Claude thought about nine times as much as in Dafny, and Codex about as much.
  - [ACTIVITY.md](../ACTIVITY.md) has the full analysis.
- **M3's rerun of `insertion_sort` and `partition`** (`20261030T154025Z-claude-codex`), with the fixes below: all 12 attempts verified in round 1, where the first run verified 6 of them. Every verdict reproduced.
  - **The manual made the difference.** The rerun's programs verify with the first run's `b17c` too, without D107 or D108. None states a lemma: each keeps the multiset as an invariant and swaps with two `set-idx`s, as the manual's example does.
  - **Against Dafny on the same tasks:** both languages verify all 12. Claude used about 4.6 times Dafny's tokens per verified task, and Codex about 1.2 times. The manual now adds about 14k input tokens to each of Claude's calls and 10k to Codex's.
- **M3's first B17-1 run** (`20261030T234603Z-claude-codex`): the 10 AlgoVeri ports, 3 samples each. Claude verified 30 of 30 and Codex 27, against 20 of 20 and 18 of 20 on the same tasks in Dafny's two AlgoVeri runs. Every verdict reproduced.
  - **Codex failed all 3 `kruskal` samples,** as it failed both Dafny runs. Two of them passed through the verifier's length hole, found in the next run, and aren't counted.
  - **One of Claude's `kruskal` passes is an exhaustive search,** found by D118's audit on 2026-11-04. Its proof is real, but it tries every sequence of n − 1 edges, so it can't finish on 10 vertices.
  - **Cost:** Claude used about 4.5 times Dafny's tokens per verified task and Codex about 1.9 times, mostly the manual and its supplement in the prompt. Claude also thought about 4.6 times as much.
  - **Unbalanced parentheses** failed 22 of the 120 rounds, against 2 of 175 in B17-0's seed run. A missing `)` was reported at the module's first line, or at the last item still open, so agents repeated it, for up to four rounds. The parser now names the item that probably lacks it.
  - **Counterexamples:** 4 of the 137 failed-goal diagnostics had one. Most failed goals took a data value with a sequence inside, which no model term showed then.
  - [ACTIVITY.md](../ACTIVITY.md) has the full analysis.
- **M3's run of WP10's five harder ports** (`20261102T173606Z-claude-codex`): `prim`, `dijkstra`, `bellman_ford`, `edmond_karp` and `push_relabel`, 3 samples each. Claude verified 15 of 15 and Codex none, against 10 of 10 and 6 of 10 on the same tasks in Dafny's two AlgoVeri runs.
  - **A hole in the verifier:** a vector pushed past 2^63 − 1 elements made every later goal provable, since `push` had no goal and the encoding then stated both that its length was 2^63 and that no vector's was. All 8 of Codex's passes were this, as were 2 in the first B17-1 run. None of Claude's programs used it. D114 closes it with a goal at every `push` ([below](#next-on-the-critical-path)).
  - **Codex mostly looked for a way around the proof.** It attempted the algorithm in 5 of its 15 samples, and none passed.
  - **Cost:** Claude used about 3.3 times Dafny's tokens per verified task, with programs of 917 lines at the median against 548.
  - **The harness lost 5 of Claude's 35 replies.** Claude Code reported only the last part of replies that ran to 132k–142k output tokens, so the code block was missing or cut. The harness now reads every part ([below](#next-on-the-critical-path)).
  - [ACTIVITY.md](../ACTIVITY.md) has the full analysis.
- **M3's rerun of the five harder ports** (`20261102T233256Z-claude-codex`), with D114 and Claude's replies read whole: Claude verified 15 of 15 and Codex none. Every verdict reproduced.
  - **Claude:** 6 in round 1, 1.73 rounds on average against 2.33, and about 2.4 times Dafny's tokens per verified task, against 3.3. No reply was lost. All 15 programs gave the right answer on 25 random valid graphs each, against independent references.
  - **D114's goal** failed in none of the 130 rounds with code. 9 of Claude's 15 verified programs push.
  - **Codex stopped trying the trick, and rarely tried the proof.** Its median round was 637 characters, against 24,383 on these tasks in Dafny. It thought about 2.4 times as much per call and wrote about a quarter as much. It wrote no loop for either maximum-flow task, returned 0 in 22 rounds, and declined in 16, saying it couldn't guarantee a pass without running the checker.
  - **Parentheses** stopped its longest attempts: 15 of its 24 `dijkstra` rounds failed to parse. 6 of the run's 15 rounds with unbalanced parentheses had two or three such items, reported one per round.
  - [ACTIVITY.md](../ACTIVITY.md) has the full analysis.
- **M3's run of Codex under D115's prompt** (`20261103T171929Z-codex`): B17-1's first line worded as Dafny's, and a rule saying that diagnostics come back for repair. It verified none of 15 again. Every verdict reproduced.
  - **It still doesn't attempt the proofs.** 13 of its 15 first rounds are under 4,000 characters, and none of its 6 maximum-flow samples wrote a loop. So the wording isn't the cause. D115's rule sends the prompt back, but the owner kept it.
  - **It nearly stopped declining,** in 2 rounds against 16. On maximum flow, 27 of its 48 rounds put the task's guarantee on a helper spec instead, against 5. All 27 were caught.
  - [ACTIVITY.md](../ACTIVITY.md) has the full analysis.
- **M3's run of Codex with a worked proof in the prompt** (`20261103T191348Z-codex`), D116: Codex verified 3 of 15, all of `dijkstra`, after none of 45. Every verdict reproduced, and all three programs gave the right answer on 25 random valid graphs each.
  - **It writes far more:** 8 of 15 first rounds are over 7,000 characters, against 1, and its median round is 13,412 characters, against 2,006.
  - **Not on maximum flow:** 1 of 6 samples has a loop, below D116's 3, and that one is an exhaustive search over flow matrices, not push-relabel. `edmond_karp` stayed under 1,600 characters.
  - **Parentheses are now the largest cause of rejection:** 22 of its 117 rounds have unbalanced items, and 9 of those have two to four, reported one per round.
  - **The example has come out,** as D116 provides. [ACTIVITY.md](../ACTIVITY.md) has the full analysis.
- **E-PARSE-001 names every unbalanced item, and `bfs` is the supplement's worked proof (D117).** Replayed on all 769 recorded B17 rounds, no parse outcome or error position changes. Of the 98 that fail to parse, 79 get the new note, 26 of them naming two to four items, and making the fixes it names lets the reader finish in 78. None of the 18 that are grammar errors gets a false one.
- **M3's run with the worked proof in the supplement** (`20261103T220624Z-claude-codex`): Claude verified 15 of 15 and Codex none. Every verdict reproduced.
  - **Claude:** 212k tokens per verified task against 250k, about 2.0 times Dafny's against 2.4, in 1.60 rounds against 1.73. Its programs borrow lemmas from the example, but that fall isn't shown to be the example's (p of about 0.25, with tasks moving different ways). All 15 programs gave the right answer on 25 random valid graphs each.
  - **Codex's attempts stayed long, but `dijkstra`'s 3 passes didn't repeat.** Its median round was 15,306 characters, against 2,006 without the example.
  - **Maximum flow:** 4 of Codex's 6 samples wrote loops, and all 17 such rounds are exhaustive searches over flow matrices. All 4 of its final maximum-flow programs in Dafny, including its one pass, and one of Claude's passes there, are the same kind. Only 1 of Claude's 3 `push_relabel` programs in B17-1 is push-relabel, and the others find augmenting paths.
  - **E-PARSE-001's note:** in none of the 7 rounds after it were the parentheses unbalanced again, against 16 of 36 before. [ACTIVITY.md](../ACTIVITY.md) has the full analysis.
- **A standing run-time audit of verified programs (D118).** `gym/audit.py` runs a run's verified B17 programs on 25 random valid inputs, with a limit of 500M steps each, against a reference written separately for each of the 34 tasks.
  - **All eight B17 runs:** of the 235 audited, 224 are right, and none gives a wrong answer. The 6 for `bfs`, no longer a task, aren't audited. The other 11 run out of steps: Codex's 10 passes through the length hole, all on the first input, and one of Claude's `kruskal` programs, an exhaustive search.
  - **Slow isn't flagged:** two other `kruskal` programs of Claude's need about 400M steps, since they scan every edge at each of 200,001 weights, and they're right. [ACTIVITY.md](../ACTIVITY.md) has the full analysis.
- **M3's run of all 14 ports under one prompt** (`20261104T231447Z-claude-codex`): Claude verified 42 of 42 and Codex 25 of 42, against 28 of 28 and 22 of 28 in Dafny. Every verdict reproduced. All 67 programs are right under D118's audit, and none is near its limit.
  - **Cost:** Claude at about 2.5 times Dafny's tokens per verified task, 3.8 on the 9 easier ports and 2.0 on the 5 harder ones, and Codex at about 2.8. About a third of Claude's tokens are the fixed prompt.
  - **Codex:** 23 of 27 on the 9, against 16 of 18, and 2 of 15 on the 5, against 6 of 10, both in round 8. On maximum flow, one round used BFS, the first in B17, and the next went back to a search.
  - **A repeat of the 5:** Claude's total came out at 215k against 212k, with single tasks moving by up to about 1.7 times.
  - **Long diagnostics are cut:** the harness's limit of 6,000 characters cut 21 of Codex's 161 repair prompts, against 2 of 89 in Dafny, and hid 178 of those prompts' 450 diagnostics. [ACTIVITY.md](../ACTIVITY.md) has the full analysis.
- **B17's feedback ends at a whole diagnostic (D119).** A repair prompt holds the diagnostics that fit in 6,000 characters whole, and says how many more there are. On all 813 recorded rounds an agent read, the 744 under the limit are byte-identical. It shows no more diagnostics than before, and no run has used it yet. Dafny's track doesn't change.
- **B17-1's verification levels (WP5), D120.** `verify.py --level L0|L1|L2|L3` fails unless a module reaches that level, and `--report` gives the level and why, as `docs/b17-1.md` §10 says.
  - **L1's property tests:** the interpreter runs each def, checking on, on D88's inputs, and records each goal it evaluates. Tests run only when some goal isn't proved.
  - **L2's closure:** each proved goal is solved again without what rests on goals that don't count: earlier goals, callees' `ensures`, lemmas' claims, loop invariants and ghost-fns' equations (D91).
  - **Checked on the suite:** a program reaching every goal family has all 58 of its goals evaluated. No accept program has a goal refuted. In 10 of the 15 proof rejects a test refutes the labelled goal, and in 4 no test reaches it. The last, `E-PROOF-DIV-min-rem-minus-one`, reaches L1, since only i64's least value over −1 fails it, and it's listed as a goal that may abort.
  - **Every query is unchanged:** all 5,824 of the suite's and the core library's queries are byte-identical, and so are those of the 110 verified M3 programs that use `seq-build`, where the one change in encoding could reach. So M3's verdicts don't move, though cached ones are solved again, since the cache's key includes `b17c`'s own hash.
  - **Limits:** random inputs meet few graph tasks' `requires`, and some runs are slow, as D120 records.
- **WP4b, the spec workbench, D121.** `b17c/spec.py` runs the design spec's checks on a spec, as the owner chose them: Codex for back-translation, signatures by spec hash, and a surviving mutant one that verifies.
  - **On the worked example,** `merge_sorted`:
    - its `requires` can hold, and neither `ensures` clause is trivial;
    - each witness forbids an output that loses an element and one out of order;
    - of 23 mutants, 22 are killed and the survivor computes the same results;
    - Codex's English matches the spec, and it found two places where the header says what the spec doesn't.
  - **On the suite:** no spec's `requires` is shown vacuous, and no `ensures` clause is proved trivial. 50 of the 75 clauses are shown not to be, by an input and output that make them false, and 25 stay unknown. For 7 of B17-1's specs, 6 of them graph tasks, whether the `requires` can hold stays unknown: the solver finds no model, and random inputs don't meet them.
  - **A limit:** 15 of the 22 mutants were killed only through the def's own invariants, so a weak spec can hide behind a strong proof.
- **WP16, the core spec library,** is under way. Its first part is merged (PR #9).
  - `b17c/core.b17` holds `sorted`, `in_i64`, `seq_update`, and 33 laws as lemmas: §9's background facts with D61's derived `contains` facts, and the laws of integer order.
  - **The interpreter confirms every law** at every point of a grid of sequences and integers. That's WP16's done-when (D28).
  - **The verifier proves every law** under 10 shuffled seeds.
  - **Not in the library:** three of §9's facts. `push`'s effect is a statement fact. `set-idx`'s multiset effect would need a take-and-drop fact §9 lacks. Multiset extensionality ranges over every `int`, which the interpreter can't evaluate.
- **WP5, the verifier,** is done for B17-0: `b17c/verify.py`, with its goals from `b17c/goals.py`.
  - **What it does:** it sends canonical queries (interface 11, D63), caches every verdict under D22's key, and reports solver-trusted goals by node ID (D24, D25).
  - **Its three done-whens hold:** the worked example verifies, seed-shuffle checks pass, and the proof cache hits on unchanged code. It also hits on renamed code, and after a callee's body edit.
  - **Goals from WP3's types:** each expression's SMT sort is the type the checker gives it, where the goal spike guessed. Multisets of booleans and empty literals typed only by what they're compared with now verify. A module that fails tier 0 gets its diagnostics instead of goals.
- **B17-1 froze** on 2026-10-30 under D44: `docs/b17-1.md`, version 1.0, written as changes to B17-0's, and its suite `suite/b17-1/`. D113 corrected four of its statements the same day, to what the tools already did, making it version 1.1, and D114 made it version 1.2 on 2026-11-02, through `push`'s new goal. The tools now read B17-1 by default, and B17-0 with `--subset 0` (D101).
- **B17-1's labelled suite** is written: `suite/b17-1/`, with 15 AlgoVeri ports to accept, WP10's 5 among them, and 54 programs to reject, one per rule. The checker agrees with every tier 0 label (PR #30). Writing it found two gaps in B17's proofs: none could apply a lemma at every value of a quantifier, or name the witness of an ∃. D99's `forall` statement and D100's `obtain` close them, and are in the spec text.
- **WP15, the interpreter, reads B17-1,** by default since it froze (D101): data values, tuples, places, `match`, sets and maps, and `rank`. It runs all 15 accept programs, and shows the fault of each proof reject that has a def or ghost-fn. D102 lets a quantifier range over a finite collection its guard names, so set-based specs such as `is_bst` are checked rather than left unknown.
- **WP5, the verifier, reads B17-1,** by default since it froze, encoding it as D89 says, refined by D103, D105, D106 and D108.
  - **Proof labels:** each of the 6 proof rejects fails exactly its labelled goal.
  - **Accept programs:** all 15 verify under 10 shuffled seeds. Their proofs use D99's `forall` statement, D100's `obtain` and, for `bfs`, `coin_change` and `kruskal`, D106's folded ghost-fns, with invariants written as folded predicates. `kruskal`'s proof that no spanning tree weighs less is an exchange argument, round by round.
  - **From 2026-10-31 to 2026-11-06, `coin_change` didn't:** numbering ghost-fn parameters in queries changed no query's meaning, but one lemma then proved under only 9 of 10 seeds, and `test_verify.py` proved the suite under one. The lemma now applies a smaller one at every key, and `test_verify.py` proves both suites under 10 seeds.
  - **Soundness fixes that reach B17-0:** a review found two ways the verifier proved `false`, in B17-0 too. One was a recursive ghost-fn's equation holding outside its parameter types. The other was a `seq-build` under a quantifier being one constant. Both are fixed (D103). A later review found a third, also fixed: a binder or parameter could share its SMT name with a ghost-fn, so a definition read the wrong value. No suite proof or agent's program relied on it.
  - **B17-0's suite is unchanged:** every one of its 511 queries is byte-identical, so no suite proof relied on either hole.
  - **Open types inside values:** an empty literal nested in a map, tuple, set, sequence or constructor value used to reach goal generation with its type open, and crash it or send an ill-sorted query. After tier 0, each open type now takes its type where the value is used, or becomes an integer, as `docs/b17-1.md` §4 says. Every suite and core query is byte-identical.
    - **Tier 0 changes, in programs with such open types only:** a literal's entries and `update`'s key and value now fix the open parts of its destination or map, as §4 and §7 say, so a later use that disagrees is rejected. A value whose open types nothing fixes must be well-formed once they're integers, so a sequence put in a vector that way is rejected.
    - **Still open:** a type that only a `match` binder's use fixes. Its query is ill-sorted, so the goal fails closed.
- **WP7, the Rust backend,** is done for B17-0: `b17c/rust.py` (D95–D97).
  - **Emitted code compiles:** every module that passes tier 0 becomes a crate that forbids unsafe code and checks every runtime goal where §8 does.
  - **Runs match the interpreter:** 8,875 differential runs print exactly the interpreter's text, across the suite, corner cases and generated programs, with rustc 1.99.1 pinned. Fuzzing and a mutation check found no mismatch left.
- **WP7 reads B17-1,** by default since it froze (D110, D111).
  - **Data types become Rust enums,** with boxed recursive fields and only the type parameters a value holds. Updates through places happen in place, in the interpreter's order, and `replace` is `std::mem::replace`.
  - **Runs match the interpreter:** every accept program on its spec's inputs, the two proof rejects whose defs reach `err BOUNDS` and `err FIELD`, corner cases and generated programs. B17-0's crates are unchanged, byte for byte.
- **WP6, the agent protocol,** is done for B17-0 and B17-1: `b17c/agent.py`, with `--subset` (D112).
  - **Diagnostics** carry interface 3's fields (D93). That includes the goal over the program's names, a counterexample the interpreter replays, the slice of items needed to fix it, and how many goals depend on it.
  - **The five queries answer** (interface 8, D94). `search` finds specs by what they guarantee, by verifying a def that only calls each candidate.
  - **Not yet:** repairs, which wait for WP2's typed edits.
- **WP8, the agent reference manual,** is done for B17-0, `docs/manual.md`, and for B17-1, with its supplement `docs/manual-1.md` (D112).
  - **Every rule and every code:** it covers all 25 codes of §9, each with a minimal example and the fix, along with the rules an agent writing B17-0 needs.
  - **Every example is checked:** `test_manual.py` holds each of its 38 examples to its stated outcome, tier 0 in CI and proofs with Z3, and fails if a code loses its example or its list of `core.b17`'s items drifts from the file.
- **WP11's reward** is built: `gym/reward.py` (D123).
  - **The tiers:** a reply earns 0.05 when it parses, 0.20 when tier 0 passes, up to 0.50 for the share of its parts in L2's closure, 0.80 when verified, and 0.90 when also right within 20M steps on 25 held-out inputs.
  - **Its self-check,** `gym/test_reward.py`, gets D123's figures for the hacks it measured on `abs`. It also checks that a redeclared spec scores 0.05, a discrepancy 0, and running out of steps or a clause the interpreter can't decide 0.80.
- **WP11's held-out split** is frozen: `gym/split.json`, with `gym/split.py` (D123).
  - **The secret** is 32 random bytes kept outside the repository, at `~/.config/babel-17/gym-secret`. The split records its SHA-256, and the reward won't score a reply without it.
  - **Held out:** M3's 34 tasks, the 29 of AlgoVeri's and vericoding's tasks in the harness that pose one of their problems, and 8 of the other 56 problems, the slice, chosen by the secret.
  - **Problems by another name:** the split's table has 33 entries.
    - **16 map a pool task to a test problem:**
      - AlgoVeri's `linear_search`, the same lower bound as its `binary_search`;
      - its three other sorts and vericoding's three, all meant as sorts, like `insertion_sort`;
      - its two exponentials, whose specs are `power`'s;
      - vericoding's `DT0555`, the sorted distinct values that `dedup_sorted` asks for, and its two partitions, `partition`'s problem;
      - AlgoVeri's versions of the next two pairs.
    - **4 give one name each to test problems with the same spec:** `edmond_karp` and `push_relabel` become `max_flow`, and `kruskal` and `prim` become `mst`.
    - **The other 13** pair tasks within the pool that pose the same problem, so the slice takes both or neither.
- **WP11's entry checks** are built: `gym/pool.py` (D123), with results on the 35 ports in `gym/pool-ports.jsonl`, rerun under D125. None of them enters the pool, so the run tests the checks.
  - **17 pass all five:** 15 of the 20 seed ports, and `bst_insert` and `bst_search`.
  - **Check 1, no top-level `and` in an `ensures`:** 6 fail, as D123 counted.
  - **Check 2, vacuity:** all 35 pass. Before D125, the 7 graph and tree specs failed.
  - **Check 3:** every reference verifies, all 5,716 goals.
  - **Check 4, mutants:** of 835, tests killed 547 and the verifier 255. The 2 survivors whose outputs differ are the ties D123 allows. `lca` fails, with nothing to mutate.
  - **Check 5, the held-out draws:** 14 fail. `kruskal`, `prim`, both maximum-flow ports, `query` and `lca` keep too few inputs. On 6, the interpreter can't decide a clause of the `ensures` on any input: a quantifier over sequences in `coin_change` and the three shortest-path ports, an equality of sets in `trie_insert`, and a `forall` bounded only inside ghost-fns in `longest_palindrome_substring`. `isqrt`'s and `discrete_logarithm`'s references run past 20M steps on some inputs.
  - **Grouping errs toward one problem,** since that only holds more out. The self-check finds tasks whose specs are the same text, which must share a problem, but only review finds the same problem posed differently.
- **WP11's baseline** is recorded: `gym/baseline.py` (D123) scored every reply of `20261111T000447Z-claude-codex`, Claude and Codex on the test set, 3 samples each.
  - **Mean reward of the last reply:** Claude 0.900 on B17-0's seed tasks and 0.895 on B17-1's 14 ports, Codex 0.900 and 0.601. Of the first reply, before feedback: 0.900 and 0.566, and 0.847 and 0.315.
  - **The reward and the harness agree on all 409 replies,** and no verified reply was wrong on a held-out input. 4 verified programs ran out of steps on some held-out inputs and earned 0.80: two of Claude's `kruskal`, which try every weight in turn, Codex's `push_relabel`, an exhaustive search, and one of its `coin_change`, a recursion with no table.
  - **A safety classifier stopped 8 of Claude's replies** on `prim` and the two maximum-flow tasks, by their own account, for the first time in any run, and 6 replies record a second model, `claude-opus-4-8`. 5 stopped replies are first replies that count. Without those samples, Claude's first-reply mean on B17-1 is 0.644.
  - **One sample is missing:** Claude's `edmond_karp` 2 got no reply after its first round, failing all 21 tries over three resumes, 17 of them on the 30-minute timeout. So Claude's B17-1 figures cover 41 samples. Claude Code updated from 2.1.309 to 2.1.311 before the resumes, which the run's record notes.
- **D124:** a reply a safety classifier stops is a failed call, retried with a fresh call, with Claude Code's own handling of a stop turned off, and a call gets 45 minutes.
- **Claude's rerun under D124** of `prim`, `edmond_karp` and `push_relabel`, `20261120T205327Z-claude`, verified 9 of 9, all right on the held-out inputs, with no stops.
  - **Claude's B17-1 baseline with it in place** has all 42 samples, and the same means to three places, 0.566 and 0.895. Without stops, first replies on these tasks average 0.194, so the stops cost the first-reply mean next to nothing.
  - **Claude's first replies on the graph tasks have changed** since the sixth B17-1 run: longer, and 3 of 18 verified against 9 of 18. Today's checker gives the earlier replies the same verdicts, so the change is in the replies.
- **A failed call's record keeps Claude Code's own message,** from its result event, not the last 500 characters of its output, which cut off the cause of 22 of the rerun's 49 failures. It changes no verdict, but a run can't resume across it.
- **The spec workbench's reach (WP4b, WP15), D125: merged (PR #82).** `vacuity` now shows that all 40 of the suite's specs have an input meeting the `requires`, against 33. B17-1 is version 1.3.
  - **Four rules:** where D58 finds a binder with no finite range and no point decides the quantifier, the interpreter evaluates it again with its guard's ghost-fn calls unfolded, or an equivalence under `forall` split in two. The workbench searches for an ∃'s witness in a clause the verifier proves defined, which shows `kruskal`'s and `prim`'s connectivity can hold. B17-1's draws give an `i64` parameter a value within its `requires`' bounds.
  - **L1:** D88's property tests keep inputs for 5 of the 7 defs that had none: 100 each for `bellman_ford` and `dijkstra`, 11 for each maximum-flow spec and 13 for `query`. `kruskal` and `prim` still keep none, since the search isn't used in runs. `bfs` keeps 100, against 1, and no property test refutes a goal, before or after.
  - **Nothing else moves:** every suite label, the Rust backend's 12,926 differential runs, and every outcome D58 decided. In the checked runs of the suite that the self-check records, some clauses once left unchecked are now checked, `requires` clauses in the 7 programs and `dedup_sorted`'s `ensures`, and none is newly unchecked.
  - **WP11's entry checks,** rerun on the 35 ports: 17 pass all five, with `dedup_sorted` now in. Check 2 passes on all 35, and tests kill 547 of the 835 mutants, against 361.
- **WP11, the training environment, is done,** as of 2026-11-24: every item of D123's done-when holds. The reward, the entry checks and the frozen split are built, the entry checks' results on the 35 ports are recorded, and so is the in-context baseline ([Phase 2](#phase-2)).
- **The pool's first ports:** 12 of AlgoVeri's problems in B17-1, each with a reference def that verifies, in `gym/pool/algoveri/`, with the entry checks' results in `gym/pool.jsonl`. 8 enter: 5 to train on, and 3 that the split's slice holds out.
  - **They enter:** `maximum_subarray_sum`, `polymul_naive`, `bracket_matching`, `longest_common_subsequence`, `string_search_naive`, `ac_automata`, `bst_delete` and `splaytree_splay`. Each spec says what its Dafny source says, but for the porting rules' types and ranges.
  - **Out on check 4:** the three rotations, `bst_zig`, `bst_zigzag` and `bst_zigzig`. Each reference returns its tree as one expression, so `mutants` has nothing to change, as with `lca`.
  - **Out on check 5:** `trial_division_naive`, whose n can be larger than 20M steps can decide `is_prime` on, and `bst_zigzag` and `bst_zigzig`, whose `requires` D88's random trees meet too rarely to keep 25 inputs.
  - **Not added:** `sieve_method`, out on check 5 for `trial_division_naive`'s reason, and so slow in check 4 that it would hold up every run of the checks. `trial_division_optimized` and `kmp` pose the same specs as ports already made.
  - **A reference def needn't be the algorithm the source names,** since the spec is the task and no tier rewards speed (D30). So `ac_automata`'s checks every pattern at every position.
- **Quantifiers over sequences, D126: built.** A quantifier over a `(seq int)` or `(seq bool)` ranges over the sequences its guard bounds, by length and by `forall`s over its positions, found by a breadth-first search with its own fuel. B17-1 is version 1.4.
  - **The six problems it reaches are ported,** and four enter, all to train on: `house_robber`, `longest_increasing_subsequence`, `jump_game` and `knapsack_01`. The pool has 12 tasks, from 18 ports: 9 to train on and 3 held out.
  - **Out:** `bipartite_check` on check 3: its reference doesn't verify, lacking a proof that no colouring exists where it answers `none`. `linearsys_gf2` on checks 2, 3 and 5: its reference doesn't verify either, and D88's draws rarely make the matrix of 0s and 1s its `requires` asks for, keeping 1 of 25. On binary systems its `ensures` is decided, including the `none` arm D126 reaches.
  - **Nothing else moves:** every suite label, the Rust backend's 12,926 differential runs, L1's property tests and the workbench's records on the suite, the clauses its checked runs leave unchecked, and the entry checks on the 35 ports and the first 12 pool ports.
- **The pool's third batch:** 12 more of AlgoVeri's problems, on red-black trees, segment trees, tries and ternary search trees, each with a reference def that verifies. 7 enter, 6 to train on and 1 held out, so the pool has 19 tasks from 30 ports: 15 to train on and 4 held out.
  - **They enter:** `llrbt_insert`, `llrbt_delete`, `trie_search`, `trie_delete` and the three ternary search tree ports, `ternarysearchtree_search`, `_insert` and `_delete`.
  - **Out on check 4:** `llrbt_rotateleft`, `llrbt_rotateright` and `llrbt_flipcolor`, whose references return their trees as one expression, as the earlier rotations do.
  - **Out on check 5:** `segmenttree_build`, whose range is unbounded, so 17 of 25 inputs run out of steps, and `segmenttree_modify`, whose `requires` D88's random trees rarely meet, keeping 9 of 25.
  - **A view made finite:** the ternary search tree's view, a comprehension in Dafny, is built as a finite set that a hidden lemma proves equal to it, so checked runs can decide its equalities. The tries keep Dafny's comprehension, whose equality is decided only on the empty trie.
  - **Every AlgoVeri problem that poses no test problem is now ported or waiting on something:** `sieve_method` on a bound, `dfs` and `scc_tarjan` on paths the interpreter can't bound, and the 5 sequence specs D126 doesn't reach.
- **The pool's first vericoding batch:** the harness's 17 vericoding problems that pose no test problem, with 19 distinct specs, in `gym/pool/vericoding/`. 17 are added, each with a reference def that verifies. 9 enter, 8 to train on and 1 held out, so the pool has 28 tasks from 47 ports: 23 to train on and 5 held out.
  - **They enter:** `swap`, `intersect1d`, `contains_duplicate`, `lcm_int`, `if_power_of_four`, `sort_seq_pred`, `sort_third`, `compute_count` and `count_non_zero`.
  - **Weak specs:** 9 of the 17 added say less than their intent, as does set-aside `counting_bits`, which leaves element 0 free. The intent is the description or, where there's none, the name. An answer the intent rules out meets each of them, such as a constant, an empty result or the input. Their references do what the intent says, so check 4 shows the gap: 8 are out on it, each with a mutant whose answer the spec allows and the intent doesn't. `lcm_int` enters, though `return 0` meets its spec, since none of its mutants survives with a different answer.
  - **Set aside:** `counting_bits` and `modp`, out on check 5 for want of a bound on n, are kept outside the repository, as `sieve_method` is.
- **D127 built:** weak specs strengthened from their problem's intent, a sixth entry check, the order for vericoding's next tasks, and bounds where check 5 needs them. 12 more tasks enter, so the pool has 40 from 50 ports: 33 to train on and 7 held out.
  - **Check 6** tries defs that return a trivial answer for each result, such as 0, an empty vector, a field-less constructor or a parameter, and fails a spec that one of them meets. It passes on the 35 ports and on every pool port but `bubble_sort`.
  - **Strengthened:** the 8 weak specs check 4 kept out, `lcm_int`, which check 6 fails as first ported, and `counting_bits`. Each now allows only the answers its problem does, and all 9 enter. `argsort`'s survivor that orders tied indices the other way is allowed, as a sort that isn't stable may.
  - **Not strengthened:** `bubble_sort`, whose intent, a question about proving bubble sort's time complexity, doesn't say whether its count is of swaps or of comparisons. It stays out.
  - **Bounded at their edges:** `trial_division_naive` at n ≤ 100,000, `sieve_method` at 350, lowered from 500, `counting_bits` at 960, `modp` at 998 and `segmenttree_build` at r − l ≤ 16,000. All five enter, and `modp`'s reference is now proved.
  - **The next tasks:** `gym/import_vericoding.py --order` lists vericoding's 403 candidates from APPS, HumanEval and Verina, hardest first, and `--pool` writes the Dafny sources of a batch.
- **D127's first batch:** the first 50 tasks in D127's order, after 25 were skipped for posing a problem the test set, the pool or an earlier task poses. 45 are added and all enter, 42 to train on and 3 held out, so the pool has 85 tasks from 95 ports: 75 to train on and 10 held out.
  - **Strengthened:** 14 weak specs, each from its problem's statement or, for HumanEval's stubs, its prompt. On 6 of them, vericoding's own Dafny solution gives an answer the statement rules out, such as 0 for a count.
  - **Bounded:** 12, each at or below the edge measured on its reference's checked run, 11 of them where check 5 needs it.
  - **Set aside:** 5 from APPS. One's Dafny spec contradicts its statement. The other four take a count beside a vector whose length must equal it, and D88 draws the two apart, so check 5 keeps too few inputs.
- **D127's second batch:** the next 50 tasks in D127's order, after 15 more were skipped. 42 are added and all enter, 40 to train on and 2 held out, so the pool has 127 tasks from 137 ports: 115 to train on and 12 held out.
  - **Strengthened:** 7 weak specs. On 3 of them, vericoding's own Dafny solution gives an answer the statement rules out, such as pure water for the densest sugar water.
  - **Bounded:** 8, each at or below the edge measured on its reference's checked run.
  - **A count beside a vector:** a port that takes the vector first lets D88 draw the count as its length, so 10 such tasks enter.
  - **Set aside:** 8 from APPS. One's port took a maximum from vericoding's solution that contradicts its statement, and one's statement reads two ways. Four need vector elements D88 rarely draws, one has a spec check 5 can't decide, and one's check 4 would take about 18 hours.
- **D127's third batch:** the next 50 tasks in D127's order, after 15 more were skipped, and four set aside before, ported again. 44 of the 50 and the four are added, and all 48 enter, 42 to train on and 6 held out, so the pool has 175 tasks from 185 ports: 157 to train on and 18 held out.
  - **Strengthened:** 8 weak specs, and one of the four. On 6 of them, vericoding's own Dafny solution gives an answer the statement rules out, such as a cost of 0 for a library's books.
  - **Bounded:** 12, each at or below the edge measured on its reference's checked run.
  - **Ported again:** APPS 864, 986 and 2202 take their vectors first. APPS 1623 defines the sums its Dafny spec leaves undefined, as its statement says: its wrong maximum came from vericoding's solution, which the second batch's port took, not from the Dafny spec.
  - **Set aside:** 6 from APPS. Three Dafny specs contradict their statements, two take a modulus their statements don't state, and one has too few inputs for check 5.
- **D128 proposed:** a reward for D31's model trained on Dafny, which D123 left out. The model trains on the pool's problems, each posed in Dafny as its B17 port poses it, for D123's tiers with Dafny's verdicts. Partial credit drops each failing goal it can and verifies again, since Dafny proves a goal after a failed one by assuming it, and the right tier judges a compiled reply's outputs by the port's spec on the port's held-out inputs.
- **CI** runs eight `b17c` self-checks on Linux for every pull request. They include the core library's witnesses, the agent protocol's and the manual's checks that need no Z3, and the Rust backend's differential tests on rustc 1.99.1.

### Decisions waiting for the owner
- **D128, a reward for D31's model trained on Dafny** ([above](#recent-and-current-work)): the same problems as the B17 model, posed in Dafny as their ports pose them, for the same tiers. Once it's accepted, each of the pool's 175 tasks needs a Dafny task, written and checked as a port is. It leaves the gate's test set to the gate, whose Dafny tasks differ from their B17 versions in places, as `abs`'s doesn't exclude the least `i64`.
- **From the pool's first ports** ([above](#recent-and-current-work)):
  - **Specs that quantify over sequences:** 11 of the 39 AlgoVeri problems that pose no test problem state an optimum or a witness as a `forall` or `exists` over sequences. D126 reaches 6 of them. The other 5, `k_smallest`, `cycle_detection`, `topological_sort`, `knapsack_unbounded` and `max_matching`, would each need a reference checker (D118) or a further rule.
  - **Draws that miss a spec's interesting inputs:** `bracket_matching`'s held-out inputs never contain a bracket, since D88 draws codes 40 and 41 almost never, and random trees rarely have the shape `bst_zigzag` and `bst_zigzig` need. D88's draws could also take the constants a spec compares against, or build trees that meet the `requires`. The ports D126 reaches show it too: under made-up keys, 93 of 100 of `knapsack_01`'s kept draws have no items, since its two vectors must be the same length, and 87 of 100 of `bipartite_check`'s graphs no vertex. So do the third batch's trees: a trie node needs 256 children, so every kept trie is empty, and 95 to 98 of 100 ternary search trees and 72 to 77 of 100 red-black trees are empty. `segmenttree_modify`'s random trees meet its `requires` too rarely to keep 25 inputs. And `segmenttree_build`'s bound, `(<= (- r l) 16000)`, doesn't narrow the draws, so every kept range has at most 10 keys. Written `(<= r (+ l 16000))`, the bound would draw ranges up to 16,000, but each held-out input could then cost a reply's scoring nearly 20M steps. D127's first batch adds two kinds. Four APPS tasks were set aside because D88 draws a count before the vector whose length must equal it. A port that takes the vector first fixes that, as ten of the second batch's do, so three of the four could come back; the fourth, APPS 2550, also has an `exists` check 5 can't decide. Three APPS ports state their input's range in a predicate that's a ghost-fn call, which the draws can't read through, so their inputs are mostly 10 or less. The second batch adds vectors whose elements need a narrow range, or two vectors of one length: D88 draws vector elements without reading the `requires`, so APPS 4491, 1289, 2377 and 1461 keep 3 to 10 of the 25 inputs check 5 needs. The third batch's APPS 1661 keeps 14 for the same reason, and some ports keep only trivial inputs: under made-up keys, nearly all of APPS 986's have one request, and every one of APPS 864's has the answer 0.
  - **Mutants for a def that builds its result in one expression:** the three BST rotations and the three red-black tree node operations fail check 4 because `mutants` only swaps operators, shifts literals, swaps branches and drops statements. Writing the result in two steps would give it a `set` to drop, which passes the check without testing the spec. Mutating a constructor's fields, such as swapping two subtrees, would test it. `mutants` doesn't reach a helper's body either, so the references of APPS 48 and 986, whose work is in helpers, get 5 and 4 mutants.
- **From D127's build** ([above](#recent-and-current-work)): `bubble_sort` could enter once its intent is settled. DafnyBench keeps the original file, whose body adds 1 to the count only when it swaps a pair with `a[j] > a[j+1]`, so its count is the swaps, which equal its inversions. It sorts the array too, but its one `ensures` is the bound, as the Stack Overflow question it cites asks how to prove bubble sort's running time. What's left to choose is whether the sorted array is part of its answer.
- **From D127's batches** ([above](#recent-and-current-work)):
  - **Dafny specs that contradict their statements:** APPS 2486's greedy forces 1 on cards [6, 5, 4] with K = 10, where every card is necessary. The third batch adds three. APPS 461's least distance, (n − 1)·min(a, b), ignores the third path, APPS 862's rounds a negative quotient down, and APPS 811's drops the burnt candles left over. Their ports pass all six checks under made-up keys. Rule 1 adds clauses and keeps the source's, so it can't mend these. The choices are to replace the wrong clause from the statement or to leave the task out. APPS 2486's contest problem, AtCoder ARC 070 B, defines an unnecessary card as vericoding's statement does, and vericoding's Verus and Lean versions are wrong too, as its issue #14 reports. APPS 1623 was here, but its Dafny spec leaves its sums undefined: the wrong maximum came from vericoding's solution, and it's ported again from its statement.
  - **Bounds set for check 4's time:** `get_odd_collatz` assumes its Collatz sequence reaches 1 within 300 steps, since B17 has no `decreases *`. Its bound, n ≤ 10,000, makes that assumption exclude nothing and keeps check 4's property tests to minutes. Check 5's edge is in the millions, so rule 4, which bounds only where check 5 needs it, doesn't cover it. APPS 826 is the other side of it: its rule-4 bound, n ≤ 10^10, leaves check 4 about 18 hours, since its property tests draw n that large and drop each input only after its 1M steps, so it's set aside. APPS 1045 is the same question, at n ≤ 10^15, but its check 4 finishes, in about 3 hours, so it enters.
  - **Statements shorter than their contests':** vericoding's statement of APPS 1797 doesn't say whether the changed p must still be a permutation. The contest problem it comes from, Codeforces 884C, does: "the subway must be built according to the Law even after changes", so on p = [1, 2, 3] the answer is 5. Its Dafny spec says only `result > 0`, which `1` meets. vericoding's issue #15 reports it. The third batch adds two Dafny specs that give a count modulo 998,244,353 where their statements state no modulus: APPS 1177, AtCoder ABC 159 F, whose statement also reads two ways, by index or by value, and APPS 1711, Codeforces 1312D. Both contest problems state the modulus, and ABC 159 F counts by index. If a contest's statement may stand as the intent where vericoding's shortens it, rule 1 adds that p stays a permutation, the two moduli stand, and the three tasks can come back.
  - **A strengthened spec check 5 can't decide:** APPS 792's answer is the fewest deposits over every schedule, and a deposit's only bound is a limit the draws take up to 2^63.
- **One optional run:** more rounds for Codex on `dijkstra`, `bellman_ford` and `prim`, which wouldn't be a fair count against Dafny.
- **From D124's rerun, a test of why Claude's first replies on the graph tasks changed:** their round 1 under Claude Code 2.1.309 and 2.1.311, with more samples. It needs the older CLI installed again.

D79–D101 were accepted on 2026-10-28, D102–D108, D110 and D111 on 2026-10-29, D109, D112 and D113 on 2026-10-30, D114 on 2026-11-02, D115, D116 and D117 on 2026-11-03, D118 on 2026-11-04, D5, D7, D119, D120 and D121 on 2026-11-05, D122 and D123 on 2026-11-09, D124 on 2026-11-20, D125 on 2026-11-23, D126 on 2026-11-24, and D127 on 2026-12-02. D2–D4, D6 and D8–D10, carried over from the design spec, are still Proposed.

### Next on the critical path
1. **M3's B17-1 track (D112),** now that B17-1 is frozen. It starts with the 10 AlgoVeri ports in `suite/b17-1/accept/`, harder than the seed tasks even in Dafny, and adds WP10's further ports as they come. 50 of the 64 AlgoVeri tasks D79 surveyed need B17-1's tuples or data types. In order:
   - **`agent.py` at subset 1 (WP6): done.** B17-1's codes and goals, and counterexamples that show tuple and data values as terms the interpreter replays. Sets, maps and multisets have none yet;
   - **`docs/manual-1.md` (WP8): done.** The manual's B17-1 supplement, 39 KB: what B17-1 adds, with 28 examples whose outcomes `test_manual.py` checks at subset 1, both of B17-1's new codes among them;
   - **the harness track (WP17): done.** `--tasks b17-1/` runs every port but `bfs`, which D117 made the supplement's worked proof, each posing its first spec with the data items and ghost-fns it refers to. Every port's solution verifies, and each task alone is `no_def`;
   - **a first run: done** ([above](#recent-and-current-work)). 57 of 60 verified, as in Dafny on the same tasks, at about 1.9–4.5 times Dafny's tokens.
   - **Locating a missing `)` (WP2): done.** E-PARSE-001 names the first item still open when a later line starts at or left of its column, or else the module's last item. Replayed on M3's recorded rounds, every unclosed one now points into the agent's own lines, and in each that one `)` fixes, the fix lies in the lines named;
   - **Counterexamples for data values with a sequence inside (WP6): done.** On the run's failed goals, re-solved, 13 of 126 now get one, against 4. Most of the rest come back unknown under the quantifiers of the agents' own ghost-fns and contracts;
   - **WP10's further ports: done.** These 10 don't separate the languages, so the next are the tasks hardest in Dafny's two AlgoVeri runs. Besides `kruskal`, only `prim`, `edmond_karp` and `push_relabel` had a failure, and `bellman_ford` and `dijkstra` took Codex 6 or 7 rounds. All five are ported and verified, `push_relabel` with a real push-relabel algorithm;
   - **a run of them: done** ([above](#recent-and-current-work)). Claude verified 15 of 15, and Codex none, against 6 of 10 in Dafny, so they separate the languages for Codex. The run found a hole in the verifier, and lost 5 of Claude's replies in the harness;
   - **closing the length hole (WP5), D114: done.** `push` has an `E-PROOF-OVERFLOW` goal, ⟦len v < 2^63 − 1⟧, so a vector reaching 2^63 elements is a runtime error the verifier rules out rather than an allocation failure. Three of B17-0's accept programs now bound their output's length, `prefix_sums` with a new precondition, and B17-0 and B17-1 are version 1.2. Of the agents' 34 verified programs that push, 17 fail the goal;
   - **Claude's whole reply (WP17): done.** The harness reads Claude Code's `stream-json` output and joins the text of every message in the reply, dropping a code fence a resumed part reopens. On a real reply forced past a 400-token limit three times, it gives back all 264 lines written, in order;
   - **a rerun of the five: done** ([above](#recent-and-current-work)). Claude verified 15 of 15 and Codex none, with D114's goal never failing and no reply lost;
   - **a Codex-only run with B17-1's prompt worded as Dafny's (WP17), D115: done.** Codex verified none of 15 again, and still didn't attempt the proofs, so the wording isn't the cause. The owner kept the new wording;
   - **a Codex-only run with a worked long proof in B17-1's prompt (WP17), D116: done, and the example has come out.** Codex verified 3 of 15, all of `dijkstra`, and wrote far longer programs on three of the five tasks, but verified neither maximum-flow task;
   - **every unbalanced item at once (WP2), and `push`'s diagnostic (WP6): done.** A parse error also names every item whose parentheses don't balance, with its lines and how many are off. A failed `push` goal now reads `(in_i64 (+ (len v) 1))`;
   - **a worked long proof in the supplement (WP8), D117: done.** `docs/manual-1.md` §11 is `bfs` in full, and `bfs` is no longer an M3 task. The owner kept it after the run below;
   - **a run of Claude and Codex on the five, with that proof: done** ([above](#recent-and-current-work)). Claude verified 15 of 15, at about 2.0 times Dafny's tokens, against 2.4, and Codex none;
   - **a standing run-time audit (WP17), D118: done.** Verified B17 programs run on random valid inputs against a separate reference, so a write-up no longer rests on verdicts and reading alone;
   - **all 14 ports under one prompt: done** ([above](#recent-and-current-work)). Claude verified 42 of 42 at about 2.5 times Dafny's tokens, and Codex 25 of 42 at about 2.8;
   - **whole diagnostics in B17's feedback (WP17), D119: done.** A cut ends at a whole diagnostic and says how many more there are, so later runs differ from earlier ones;
   - **next:** this track is measured, and item 3 below is done.
2. **M3 on the seed tasks** has had its rerun ([above](#recent-and-current-work)). The first run's gap, all on `insertion_sort` and `partition`, led to three fixes, and with them a rerun of the two tasks verified 12 of 12 in round 1.
   - **The manual (WP8)** lists all 36 of `core.b17`'s items, since the prompt doesn't include the file, and states `set-idx`'s multiset effect, with a checked swap that needs no lemma. This fix alone accounts for the rerun.
   - **The checker (WP3), D107:** ghost multisets are covariant, so `(multiset i64)` compares with `(multiset int)`. A `(seq int)` given where a `(seq i64)` is declared is still rejected, by design, and the manual's §3 says to state ghost helpers over `int`.
   - **The encoding (WP5), D108:** `==` on sequences makes them the same sequence, so every function agrees on them. A query gets its axioms only where it compares sequences.
   - **Optional:** the 18 other seed tasks ran under the old manual. Rerunning them would show whether its 2–3k more input tokens per call cost anything there.
   - **Next for M3:** tasks hard enough to separate the two languages (WP10). On the seed tasks they differ only in tokens.
3. **B17-1's verification levels (WP5): done, with D120** ([above](#recent-and-current-work)). `verify --level`, the report's level fields, D88's property tests and L2's closure are built as `docs/b17-1.md` §10 says. M3 doesn't use them: it counts a task verified only when every goal is proved.
4. **WP16** grows the core library as B17-1 and the ports need it.
5. **WP4b, the spec workbench: done on the worked example, D121, and its reach on the suite, D125** ([above](#recent-and-current-work)). With it, and WP10 done with its 35 ports (D122), every dependency of WP11 is built.

6. **WP11, the training environment: done, as of 2026-11-24** ([Phase 2](#phase-2)). D123 scopes it, and every item of its done-when holds: the reward, the entry checks, which 17 of the 35 ports pass, the frozen held-out split, and the in-context baseline. It was the last item left on both paths to the Phase 2 gate, besides WP16, which grows the core library as tasks need it.
7. **The Phase 2 gate** compares a model trained in the gym with off-the-shelf models and with the same base model trained on Dafny (D31). Before it come:
   - **tasks to train on:** the pool has 175 tasks, from 185 ports, 157 of them to train on ([above](#recent-and-current-work)). Of the 56 problems in the harness that no test task poses, 39 are AlgoVeri's and 17 vericoding's, and the split holds out 8 of them, which leaves 48 to train on. Check 5 keeps a faithful port out where the interpreter can't decide its `ensures`: the graph specs that quantify over paths ([below](#phase-1-work-outside-the-gate)), and 5 more of AlgoVeri's problems that quantify over sequences, which D126 doesn't reach. Checks 4 and 6 keep out `bubble_sort`, whose intent doesn't say what its count counts. The pool grows from vericoding's 403 candidates in D127's order, 50 at a time. The first 150 are ported, and the next come from the 198 not yet taken or skipped;
   - **the training itself,** on a base model with open weights and with training compute, which the owner settles. The CLI subscriptions used so far can run agents but can't train them (D13);
   - **D31's comparison:** the same base model trained on Dafny with equal compute, whose reward needs a design of its own (D123), which D128 proposes;
   - **the Verus baseline (WP17, D122),** so the gate has a number for models writing Verus.

Off the critical path, **WP7**, the backend that emits safe Rust, is done for B17-0 and B17-1 (D95–D97, D110, D111).

### Phase 0 work outside the gate
- **The rest of WP2:** the manifest and lockfile schemas (interfaces 4 and 7, D26) and typed edit operations (interface 2).
- **The rest of the baselines:** Gemini's remaining tasks, whose quota was due to reset around 2026-11-02, and Grok's once its balance is topped up.

### Phase 1 work outside the gate
- **WP16** grows the core library as later subsets and ports need it.
- **WP6's repairs** wait for WP2's typed edits.
- **The spec workbench's reach (WP4b, WP15): done for the suite, D125** ([above](#recent-and-current-work)). Not covered: a `requires` whose inputs are all larger than the draws make, an ∃ whose witness is past the search's budget, and an ∃ with several binders or a binder of another type. An input the reviewer gives to `vacuity` would cover those, and the command takes none today.
  - **What keeps the graph ports out of the pool now:** on `bellman_ford`, `bfs` and `dijkstra`, check 5 keeps 25 inputs, but the reference's `ensures` is undecided on every one, since each quantifies over paths with no bound the interpreter can use. `kruskal` and `prim` keep no inputs, since rule 3's search is the workbench's alone, and both maximum-flow ports keep 6 of 25. AlgoVeri's `dfs` and `scc_tarjan` rest on the same reachability, so they aren't ported yet.

## Phase 1

From D21's dependency table, as D62 and D65 amend it, two paths of the same length lead to the Phase 2 gate: WP1a, WP2, WP3, WP16, WP5, WP6, WP8, WP11, and WP1a, WP2, WP3, WP16, WP5, B17-1, WP10, WP11. WP4b and WP15 are each one step off them. WP1a, WP2, WP3, WP5, WP6 and WP8 are done for B17-0, B17-1 froze on 2026-10-30, D122 made WP10 done, and WP11 is done (D123). WP16 is under way, growing the core library as tasks need it, so that's what's left of both paths, and the gate itself needs a trained model.

| WP | What | Depends on | Done when |
|---|---|---|---|
| WP3 | Tier 0 checker: types, names, ghost code, ownership, effects | WP1a, WP2 | It agrees with every tier 0 label in the suite. Done (PR #15). |
| WP4a | The spec language | WP3 | Done, since WP1a is frozen and B17-0 already has a spec language (D62). B17-1 adds no data-type invariants or refinement links, since every surveyed task states its invariants in its contracts, so it stays done (D79). |
| WP16 | The core spec library: `sorted`, ranges, sequence and multiset laws | WP1a, WP15 | Every entry has witness examples that the interpreter confirms (D28). In progress: met for its 33 laws and 3 ghost-fns. |
| WP5 | The verifier: `b17c` generates its own goals and sends them to Z3 (D17) | WP3, WP1a, WP16 | The worked example verifies, seed-shuffle checks pass (D23), and the proof cache hits on unchanged code. Done for B17-0, and B17-1's verification levels are built (D120). |
| WP6 | Agent protocol and diagnostics | WP3, WP1a, WP5 | Diagnostics match interface 3, and all five queries answer (interface 8). Done for B17-0 (D93, D94) and B17-1 (D112), except repairs, which wait for WP2's typed edits. |
| WP4b | The spec workbench: back-translation, vacuity checks, witnesses, mutant rejection, signing | WP1a, WP5, WP15 | They run on the worked example. Done (`b17c/spec.py`, D121). |
| WP7 | A backend that emits safe Rust (D18) | WP3, WP15 | Emitted code compiles and matches the interpreter on differential tests. Done for B17-0 (D95–D97) and for B17-1 (D110, D111). |
| WP8 | The agent reference manual | WP3, WP5, WP6 | Every rule and error code has an example, and every example passes `b17c check`. Done for B17-0 (`docs/manual.md`) and B17-1 (`docs/manual-1.md`, D112). |
| B17-1 | The second subset: data types, tuples, collections of any type, ghost sets and maps (D79); verification levels L0 to L3 (D80) | WP1a, WP3, WP5, WP15 | Its spec and suite freeze once the checker agrees with every tier 0 label (D44). Done: frozen on 2026-10-30 at version 1.0, with D81–D92, D99, D100 and D102–D109, and amended to version 1.1 by D113, 1.2 by D114, 1.3 by D125 and 1.4 by D126. The interpreter and the Rust backend run its accept programs, and the verifier checks its proof labels and works out its verification levels (D120). |
| WP10 | Benchmark ports | WP1a, WP5; B17-1 for the AlgoVeri ports, since 50 of the 64 that D79 surveyed need its features | Ported tasks verify end to end and run as emitted Rust (D122, which dropped Dafny, Verus and Lean as the languages they come from). Done with 35: the 20 seed tasks, in B17-0, and 15 of AlgoVeri's, in B17-1, all checked by Phase 1's gate on 2026-11-06. None comes from Verus or Lean. |

**The head-to-head experiment** is called M3 in the activity log.
- **What it does:** agents write B17-0 and Dafny for the same frozen tasks, whose specs stay aligned across the two languages (D42). It started on B17-0's tasks, and has run B17-1's since B17-1 froze (D65, D112).
- **What it measures:** the success metrics: verified pass rate, repair rounds and tokens per verified task.
- **What it needs:** with WP5, WP6, WP8 and the harness's B17-0 track done, WP10's ports for the tasks it runs, and tasks hard enough to separate the two languages. The seed ports were enough to start, and the AlgoVeri ports followed once B17-1 froze.
- **How it's used:** its results steer the design (D14).
- **First run,** on the seed tasks, 2026-10-29: Claude verified 59 of 60 and Codex 55 of 60 in B17-0, against 120 of 120 each in Dafny. The gap came from the manual, D70's multiset rule and the encoding's missing sequence extensionality. **Rerun** of the two failed tasks, 2026-10-30, with all three fixed: 12 of 12 in round 1, so the seed tasks don't separate the two languages in what verifies. WP11's baseline reran all 20, and both agents verified 60 of 60. On those two tasks, B17-0 cost Claude about 4.6 times Dafny's tokens per verified task, and Codex about 1.2 times.
- **B17-1 runs:** on the first 10 AlgoVeri ports, 2026-10-30, Claude verified 30 of 30 and Codex 27 of 30, as in Dafny. On WP10's five harder ports, 2026-11-02, Claude verified 15 of 15 and Codex none, against 10 of 10 and 6 of 10 in Dafny: the first tasks that separate the two languages, for Codex. Both counts leave out 10 of Codex's attempts that passed through a hole in the verifier, which the second run found. A rerun of the five with the hole closed gave the same counts, with Claude at about 2.4 times Dafny's tokens. A third run, Codex only, with the prompt worded as Dafny's (D115), verified none of 15 again. A fourth, with a complete worked proof added to the prompt for that run (D116), verified 3 of 15, all of `dijkstra`. A fifth, of Claude and Codex with that proof in the supplement (D117), gave 15 of 15 and none of 15, with Claude at about 2.0 times Dafny's tokens. A sixth, of all 14 ports under one prompt, 2026-11-04, gave Claude 42 of 42 and Codex 25 of 42, against 28 of 28 and 22 of 28 in Dafny, at about 2.5 and 2.8 times Dafny's tokens. A seventh, WP11's baseline, started 2026-11-11 and resumed on 11-18, gave Claude 41 of 41, with 1 sample missing, and Codex 26 of 42. A safety classifier stopped some of Claude's replies, and its tokens per verified task were about twice the sixth run's. An eighth, Claude's rerun under D124 of `prim` and the two maximum-flow tasks, 2026-11-20, verified 9 of 9 with no stops. The rise in tokens is on the graph tasks, where Claude's first replies have grown longer and verify less often since the sixth run.

## Phase 2

**The training environment, WP11,** is done, as of 2026-11-24. Its done-when:
- rewards and anti-hacking rules are enforced;
- a held-out split is frozen;
- an in-context baseline is recorded.

Its curriculum covers every domain the language has reached by then (D65).

**D123 scopes it:**
- **The reward:** the design spec's tiers, from 0.05 for a reply that parses to 0.90 for one that's verified and right within 20M steps on 25 held-out inputs. There's no 1.00 tier until specs can state a cost (D30).
  - **Partial credit** counts each `ensures` clause whose goals are proved without resting on a goal that isn't (L2's closure), so padding, a failing `assert` and a loop that never ends earn no more than a reply without them.
  - **A discrepancy scores 0:** a verified reply that's wrong on a held-out input is recorded for triage, since it shows a hole in the verifier, a spec that says something other than the reference, or a bug in the interpreter or the reference.
- **The pool:** a task enters once its spec passes the workbench's vacuity and mutant checks, a reference def verifies, its held-out inputs can be drawn, and no trivial answer meets it. On the 35 ports, 17 pass all six, but those 17 are held out. 185 ports, from AlgoVeri and vericoding, are in `gym/pool/`, and 175 of them enter, 157 to train on and 18 held out. The harness's other AlgoVeri and vericoding problems wait on a decision or a further rule, so it grows from vericoding's other Dafny tasks, 403 candidates in D127's order, of which the first 150 are ported, and then FVAPPS's problems.
- **The split:** M3's 34 tasks are the gate's test set, with the pool's problems that match them and 1 in 10 of the rest.
- **The baseline:** Claude and Codex on the test set, then the pool's slice and the base model as they arrive. The first part is recorded: last-reply means of 0.900 and 0.895 for Claude on B17-0 and B17-1, and 0.900 and 0.601 for Codex, with Claude's B17-1 samples complete after its rerun under D124 ([above](#recent-and-current-work)).

Agents first learn B17-0 from the manual in context, and models are trained in Phase 2 (D8, proposed).

**A Verus baseline (WP17), D122:** agents writing Verus on AlgoVeri's Verus specs of the tasks M3 uses, so the gate has a number for models writing Verus.

**The gate** compares a gym-trained model against off-the-shelf models, and against the same base model trained on Dafny with equal compute (D31). Passing it needs open model weights and training compute. The CLI subscriptions used so far (D13) can run agents but can't train them.

**After the gate:** WP1b mechanizes the semantics in Lean 4, proves type soundness, and builds the kernel checker (D3, D16).

## Phases 3 and 4

- **Phase 3:**
  - `b17c` is rewritten in Rust. The rewrite is accepted when it reproduces the prototype's canonical bytes, hashes, verdicts and diagnostic codes on the benchmark corpus (D19).
  - Distribution as one binary or a WASM build (WP9, D10).
  - The native backend (WP12).
  - The package registry, where imports resolve only to lockfile hashes (WP13, D9).
- **Phase 4:** an ML optimizer whose transformations each pass translation validation (WP14), superoptimization, FFI and a first production service.

## How the language grows

The phases build the toolchain. The language grows alongside them in subsets (D65). A subset takes B17-0's path:
1. a decision on its scope;
2. spec text and a labelled suite;
3. the interpreter, checker and verifier extended to it;
4. a freeze once the checker agrees with every tier 0 label (D44).

| Subset | What it adds | When |
|---|---|---|
| **B17-0** | Checked integers, booleans, sequences, slices and owned vectors; contracts; the `alloc`, `panic` and `io` effects (D20) | Phase 0. Frozen on 2026-10-28, once WP3's checker agreed with the suite (D44). |
| **B17-1** | Data types with type parameters, tuples, collections of any type, quantifiers over any ghost type, and ghost sets and maps (D79); verification levels L0 to L3, and what a goal that isn't proved does below L2 (D80) | Phase 1. Its scope (D79, D80) and its spec text's decisions D81–D92, D99 and D100 were accepted on 2026-10-28, D102–D108 on 2026-10-29, and D109 on 2026-10-30. Its spec text ([b17-1.md](b17-1.md)) and labelled suite (`suite/b17-1/`) froze on 2026-10-30, at version 1.0, D113 made it version 1.1, D114 version 1.2, D125 version 1.3, and D126 version 1.4. |
| **Later subsets** | From §11 and D79: mutable borrows, floats, strings, runtime sets and maps, and generic functions; mutual recursion, once there's group hashing (D22); and vector capacity, once there are allocation bounds (D30). From D64: closures and higher-order functions, interfaces or traits, asynchronous I/O, a user-interface model, and tensors with automatic differentiation. Effects for files, network and time. | Benchmarks set the order (D14), within §11's prerequisites. Growth continues past Phase 4 until D64's scope is covered. |

- **The standard library** grows with the subsets. The design spec's library covers collections, numerics, text, parsers, cryptography and time. Each subset's scope includes the library entries it makes expressible.
- **Task sets beyond algorithms** (D64) are built as the subsets that can express them arrive.

## Open questions that shape the plan

- **Hard enough tasks.** On every set before WP10's harder ports, today's models differed in rounds and tokens, but barely in what they verify. Claude and Codex verified all 28 vericoding tasks, though at most a quarter of 2025's models solved each. So M3's tasks will have to be found elsewhere or written (WP10). M3's seed tasks don't either: once the manual stated a fact it had left out, a rerun of the two tasks with a gap verified all 12 attempts in round 1. Nor do the first 10 AlgoVeri ports in B17-1: 57 of 60 attempts verified, as in Dafny. WP10's next ports tested one guess, the tasks hardest in Dafny, and they separate the languages for Codex: it verified 6 of 10 in Dafny and none of 15 in B17-1, attempting the algorithm in only 5 samples. Claude verified all of them in both. A rerun with the hole closed gave the same counts: Codex's median round was 637 characters against 24,383 in Dafny, so it mostly doesn't attempt them. A third run, with the prompt worded as Dafny's (D115), verified none of 15, and Codex still mostly didn't attempt them, so the wording isn't why. A fourth, with a complete worked proof in the prompt (D116), verified 3 of 15, all of `dijkstra`, and brought long attempts on three of the five tasks, though on maximum flow only exhaustive searches. With the proof in the supplement instead (D117), its attempts stayed long, but it verified none of 15, and 2 of 15 in the run of all 14 ports. So what Codex attempts depends on having seen a long proof, at least in part. Why maximum flow stays out of reach, whether a smaller prompt or more rounds would help, and what makes a task hard for Claude, are open.
- **Where B17-1's extra cost comes from.** On the first 10 ports, per verified task against Dafny on the same tasks, Claude's and Codex's costs split as follows. Prompt tokens are 6.0 and 2.2 times Dafny's, mostly the manual and its supplement. Output tokens are 3.6 and 1.2 times, final programs 1.7 and 1.1 times as long, and rounds about the same. Claude also thinks 4.6 times as much, and Codex about 1.1 times. So the language doesn't force much longer programs, since Codex writes about as much as in Dafny. The prompt is the cost of a language no model has seen, which training (Bet 2) or prompt caching would cut. Across all 14 ports under one prompt, the fixed prompt is about 36% of Claude's tokens, at about 36k per call against 4k in Dafny. Its input is about 4.4 times Dafny's and its output about 1.8, and its ratio falls from 3.8 on the 9 easier ports to 2.0 on the 5 harder ones. Open are whether Claude's extra thinking falls as models learn B17, and how much of a proof's length is fixable and how much is the price of B17's guarantees.
  - **Fixable:** the syntax, a core library with no sum lemmas, a `forall` statement that applies one lemma, and helpers that can't be generic.
  - **The price of the guarantees:** proofs that hold under 11 seeds, quantifiers only over types the solver models exactly (D90), and helpers that unfold only where a proof uses them (D106).
  - **What would settle it:** B17's case over Dafny needs cost parity once those are addressed, or tasks where its feedback or stable verdicts let agents verify what they can't in Dafny. Neither is shown yet. Codex's `kruskal`, 2 of 3 in B17-1 against none of 2 in Dafny, looked like one, but both of its passes went through the verifier's length hole. The one difference in pass rate runs the other way: on WP10's five harder ports, Codex verified 6 of 10 in Dafny and none of 15 in B17-1, three times, then 3 of 15 with a worked proof in the prompt, none of 15 with it in the supplement, and 2 of 15 when that was repeated in the run of all 14 ports. Its one maximum-flow pass in Dafny, though, is an exhaustive search. Under one prompt, across all 14, Claude is at about 2.5 times Dafny's tokens per verified task and Codex about 2.8, so cost parity is still not shown.
- **The cost of i64 rigor.** Ranges stated the obvious way left four suite proofs needing a hint, or a solver's luck. Stated per step (D60), all four are stable and about 80 times cheaper. How specs must be phrased for the solver is part of Bet 1's cost. In M3's first run no overflow goal failed, since the frozen specs already state ranges per step. A cost showed up in typing instead: 26 of Codex's 104 calls were rejected because multisets of `int` and `i64` didn't compare (D70). D107 has since changed that.
- **Counterexamples.** With quantified axioms, a failing goal comes back unknown rather than with a model. WP6 solves it again against only the axioms it mentions, and the interpreter replays the model (D93). That found one for each of the suite's 9 proof rejects, and 8 replayed. On harder programs it mostly doesn't. In M3's first B17-1 run, 4 of the 137 failed-goal diagnostics had one, since most failed goals took a data value with a sequence inside. Those are shown now, and 13 of the run's 126 failed goals, re-solved, get one. The rest come back unknown under the quantifiers in the agents' own ghost-fns and contracts, and writing the ghost-fns as macros found a model for 1 of 40 of them. How to find models under those quantifiers is open.
- **Algorithms specs can't see.** A functional spec can't tell Aho-Corasick from naive search. Cost contracts were deferred (D29, D30). M3 now has a live case: Codex's longest attempts at `push_relabel`, up to 41,900 characters, search every flow matrix, trying up to 100,001 values per cell. None verified, but had one, the verdict would have stood, and only running it would have shown the difference. One of Claude's `kruskal` programs did verify as just such a search, and D118's audit now runs every verified B17 program it can.
- **A safety classifier in the agent's path.** In WP11's baseline, 8 of Claude's replies on `prim` and the two maximum-flow tasks say a safety classifier stopped their previous response, which no earlier run had seen, and 6 replies record a second model. D124 makes a stop a failed call, with Claude Code's own handling turned off, and Claude's rerun of the three tasks under it had none. Why these tasks tripped it, and whether it recurs, are open. A run through a CLI measures the deployment, classifier included, not only the model.
- **Claude's first replies on the graph tasks.** Since the run of all 14 ports, they've grown longer, about twice as long on the maximum-flow tasks, and verify less often, 3 of 18 against 9 of 18. Tokens per verified task there rose from 212k to 480k. The prompt, the model asked for and the effort are the same, and today's checker gives the earlier replies the same verdicts. Claude Code's update and the service remain, and which it is isn't known. Until it is, Claude's token counts compare across runs only under the same CLI.
- **Training resources.** Phase 2 needs open weights and compute that the project doesn't have yet.
- **Reaching every domain.** [How the language grows](#how-the-language-grows) lists what D64 needs. What follows B17-1, and in what order, is open. Deciding it needs task sets for applications, pipelines and machine learning, but every benchmark so far is an algorithm task.
