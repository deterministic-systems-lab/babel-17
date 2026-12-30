# Babel-17 decision log

Every design decision, in order. A proposed entry may be revised until the owner decides it. After that the entry is frozen: to change an accepted or rejected decision, add a new entry that supersedes it, and edit the old entry only to update its status.

**Statuses:**
- **Proposed:** awaiting the owner.
- **Accepted** or **Rejected:** the owner has decided.
- **Open:** a question with no proposal yet.
- **Superseded by Dn:** replaced by a later entry.

`grep '^## D' DECISIONS.md` lists every decision with its status.

D1–D11 come from the design spec, *MFL: A Machine-First Language — Design Spec (Draft v0.1)*, which is kept outside this repo. Section names refer to the spec's headings. "MFL" is Babel-17's former name (D12).

## D1 · Working name MFL · Superseded by D12
- **Date:** 2026-10-26 (spec v0.1)
- **Decision:** The working name is MFL.
- **Touches:** Summary.

## D2 · A typed semantic graph is the source of truth · Proposed
- **Date:** 2026-10-26 (spec v0.1)
- **Decision:** A typed semantic graph is the source of truth; S-expressions are the wire format.
- **Touches:** Program representation.

## D3 · Lean 4 hosts the core calculus · Proposed (timing changed by D16)
- **Date:** 2026-10-26 (spec v0.1)
- **Decision:** Lean 4 hosts the core calculus and its soundness proof.
- **Touches:** Roadmap.

## D4 · People sign specs, never implementations · Proposed
- **Date:** 2026-10-26 (spec v0.1)
- **Decision:** People sign specs, never implementations; an approved spec is frozen for its implementer.
- **Touches:** Specification layer.

## D5 · Every module opens with a prose header · Accepted
- **Date:** 2026-10-26 (spec v0.1)
- **Decision:** Every module opens with a prose header: purpose, invariants, failure modes.
- **Touches:** Specification layer.

## D6 · Every proof passes the kernel · Proposed (refined by D24)
- **Date:** 2026-10-26 (spec v0.1)
- **Decision:** Every proof passes the kernel; anything else is reported as solver-trusted.
- **Touches:** Verification model.

## D7 · Solver budgets count resource units, not seconds · Accepted (refined by D23)
- **Date:** 2026-10-26 (spec v0.1)
- **Decision:** Verifier budgets count solver resource units, not seconds.
- **Touches:** Verification model.

## D8 · In-context learning in Phase 1, training in Phase 2 · Proposed
- **Date:** 2026-10-26 (spec v0.1)
- **Decision:** Phase 1 relies on in-context learning from the reference manual; training starts in Phase 2.
- **Touches:** Training environment.

## D9 · Imports resolve only to lockfile hashes · Proposed
- **Date:** 2026-10-26 (spec v0.1)
- **Decision:** Imports resolve only to hashes already in the lockfile.
- **Touches:** Interop, packages and the trusted base.

## D10 · One static binary or WASM build, no other compiler · Proposed (deferred by D19)
- **Date:** 2026-10-26 (spec v0.1)
- **Decision:** The toolchain installs as one static binary or a WASM build, with no other compiler.
- **Touches:** Standard library and tooling.

## D11 · Phase 1 emits Rust or C · Superseded by D18
- **Date:** 2026-10-26 (spec v0.1)
- **Question:** From a comment on the Roadmap section: "Should Phase 1 emit Rust first (to reuse Verus and the borrow checker) or C (the F\* route)?"
- **Touches:** Roadmap.

## D12 · The language is named Babel-17 · Accepted
- **Date:** 2026-10-26 · **Supersedes:** D1
- **Decision:** The language is Babel-17. Source files use the `.b17` extension and the CLI is `b17c`, so the spec's `mfl verify`, `mfl gym` and the rest become `b17c verify`, `b17c gym` and so on.
- **Why:** Owner's call.
- **Touches:** Summary; Standard library and tooling; every `mfl` tool name.

## D13 · Experiments run on CLI subscriptions · Accepted
- **Date:** 2026-10-26
- **Decision:** For now, experiments drive models through the `claude -p` and `codex exec` CLIs on the owner's subscriptions, not through API keys.
- **Why:** Owner's call. Subscription rate limits pace large runs, so run sizes are planned around rate-limit windows. Subscription models can't be fine-tuned, so the Phase 2 gate will also need an open-weights model.
- **Touches:** Training environment; WP10; WP11.

## D14 · Benchmarks steer the design; they don't gate the language · Accepted
- **Date:** 2026-10-26
- **Decision:** Babel-17 gets built. Comparisons against Dafny and Verus decide which features to invest in, judged by their effect on verified pass rate, repair iterations and tokens per verified function. Examples are structured diagnostics, canonical S-expressions, explicit effects and ownership. No experiment outcome is read as "stop the language".
- **Why:** Owner's call. This answers the first question in Risks and open questions ("Is a new language needed at all?") with yes. The Phase 2 gate still governs when Phase 3 starts.
- **Touches:** Risks and open questions; Success metrics.

## D15 · This file and ACTIVITY.md are the authoritative logs · Accepted
- **Date:** 2026-10-26
- **Decision:** `DECISIONS.md` is the complete, authoritative decision log. `ACTIVITY.md` is the activity log and also holds the spec's handoff notes. The spec's Decision log section mirrors entries accepted here.
- **Why:** The owner asked for both logs in the repo. Keeping one authoritative copy stops the spec and the repo from drifting apart, and git gives history and review.
- **Touches:** How to use this spec; Decision log.


## D16 · WP1 splits, and the Lean proof moves after the Phase 2 gate · Accepted
- **Date:** 2026-10-26
- **Decision:** WP1 splits in two:
  - **WP1a, core semantics (Phase 0):** written typing rules and operational semantics for B17-0 (D20), the core-term interface (interface 6, D27), and an accept/reject suite of programs labelled with their expected verdicts. Done when all three are frozen.
  - **WP1b, Lean mechanization and kernel (after the Phase 2 gate):** the semantics mechanized in Lean 4, type soundness proven, and the kernel checker built.

  WP3's type checker must pass the accept/reject suite, and the reference interpreter (WP15, D28) must pass conformance tests derived from the semantics. Phase 0's gate becomes three things: WP1a frozen, WP2's round-trip tests passing, and WP15 passing its conformance tests. D3 stands; only its timing changes.
- **Why:** This is a scheduling tradeoff. Experiments start much earlier. The price is that, until the kernel exists, verdicts, rewards and repairs rest on the solver (D24), and a later kernel may reject results the solver accepted. Comparable mechanized-soundness efforts took several people several years (RustBelt, CakeML).
- **Touches:** Roadmap (Phase 0 gate); WP1; WP2; WP3; D3.

## D17 · b17c generates its own proof goals and sends them to Z3 · Accepted
- **Date:** 2026-10-26
- **Decision:** `b17c` turns programs and contracts into solver queries itself and sends them to Z3, with cvc5 optional later. Babel-17 never translates to Dafny. Dafny serves two other roles:
  - **Baseline:** the comparison language for experiments.
  - **Development oracle:** every seed task also exists in Dafny. When Dafny proves a task and `b17c` doesn't, the gap is triaged as one of: a bug in our encoding, a missing lemma, a budget too small, or a real difference between the two versions of the task.
- **Why:** Dafny reports status and resource use per assertion. It doesn't report the goal in normal form or which goals depend on it, and its source positions map back to node IDs only indirectly. The diagnostic schema needs all of these. Owning goal generation also brings three gains:
  - **Simpler encoding:** ownership lets the solver see plain values instead of a modelled heap. Verus reports speedups over Dafny-style encodings this way (from memory; not yet verified).
  - **Stability:** one goal per query with minimal context targets the brittleness the Mariposa study measured.
  - **A path to D6:** generated goals can later be exported to Lean as theorems.

  The cost is roughly two to three times the work of translating to Dafny. Early versions will also be more brittle than Dafny on quantifier-heavy specs.
- **Touches:** Verification model; WP5; WP6; Roadmap (Phase 1, "SMT verification").

## D18 · Phase 1 emits safe Rust · Accepted (answers D11)
- **Date:** 2026-10-26
- **Decision:** The Phase 1 backend (WP7) emits safe Rust:
  - every emitted crate carries `#![forbid(unsafe_code)]`;
  - arithmetic is explicitly checked;
  - differential tests against the reference interpreter (WP15) catch lowering errors on sampled inputs. Establishing that lowering preserves meaning is the job of translation validation (WP12).

  Bounds checks stay in Phase 1 output. Removing them using proven facts is the native backend's job (WP12).
- **Why:** `rustc` independently re-checks the ownership and type safety of every emitted program. It doesn't check Babel-17's contracts, or whether lowering preserved meaning. What it does catch is a bug in our ownership checker or lowering that would otherwise produce unsafe code, while there is still no kernel. Babel-17's `&[T]` and `Vec<T>` also map directly onto Rust, and `wasm32` is a standard target.

  C was the alternative, and `clang` is already installed. It would rest all memory safety on our own checker, and the emitter would have to avoid C's undefined behaviour, such as signed overflow and strict aliasing.

  Verus checks only its own subset, and only with specs attached, so plain emitted Rust isn't enough for it. A separate backend that also emits Verus specs could be added later as a cross-check. The cost of Rust is a rustup install of about 1 GB, needed only when WP7 starts.
- **Touches:** D11; WP7; WP9; WP12; Roadmap (Phase 1 gate).

## D19 · The toolchain is a Python prototype until Phase 3 · Accepted (defers D10)
- **Date:** 2026-10-26
- **Decision:** `b17c` is written in Python and run with uv through the Phase 2 gate. D10 is deferred until a Rust rewrite opens Phase 3. Until then, `b17c` needs Python and uv, `b17c build` needs `rustc` (D18), and the trusted base report names those toolchains. The rewrite is accepted when it reproduces the prototype's canonical bytes, hashes, verdicts and diagnostic codes on the benchmark corpus.
- **Why:** Z3's Python bindings are its most mature, and the gym is Python anyway. Until Phase 3 there is one user on one machine. D10 exists to protect outside users, who don't exist yet, and no Python prototype can meet it.
- **Touches:** D10; WP9; Standard library and tooling (Distribution).

## D20 · The first subset is B17-0 · Accepted
- **Date:** 2026-10-26
- **Decision:** B17-0 contains:
  - **Values:** checked integers, booleans, sequences, shared slices, owned vectors, mutable locals.
  - **Control:** `if`, and `while` with `invariant` and `decreases`.
  - **Contracts:** `requires`, `ensures` and ghost spec functions.
  - **Effects:** a flat set of `alloc`, `panic` and `io`.

  Effects say what a function may do, not how much. Allocation amounts are bounds under D30. Type parameters are instantiated at integers only. The rest of the Type system waits for evidence.
- **Why:** This is enough to express the worked example (D29) and the seed tasks, yet small enough to specify, interpret and verify in weeks. Dependent types, linear resources, information-flow labels, cost proofs and concurrency are research-grade, and they don't change what the first experiments measure.
- **Touches:** Type system; WP3; Worked example.

## D21 · Work package dependencies are rewired · Accepted (WP1a edges amended by D44, WP4a edges by D62, WP10 and WP11 edges by D65, and the reason for WP11's edge on WP7 by D123)
- **Date:** 2026-10-26
- **Decision:** WP4 splits:
  - **WP4a, the spec language:** depends on WP3.
  - **WP4b, the spec workbench:** depends on WP4a, WP5 and WP15.

  The full pre-gate dependency table, including the WPs added in D16 and D28:

  | WP | Depends on |
  |---|---|
  | WP1a | — |
  | WP2 | WP1a |
  | WP3 | WP1a, WP2 |
  | WP4a | WP3 |
  | WP4b | WP4a, WP5, WP15 |
  | WP5 | WP3, WP4a, WP16 |
  | WP6 | WP3, WP4a, WP5 |
  | WP7 | WP3, WP15 |
  | WP8 | WP3, WP5, WP6 |
  | WP10 | WP4a, WP5 |
  | WP11 | WP4b, WP5, WP6, WP7, WP8, WP10, WP17 |
  | WP13 | WP2, WP5 |
  | WP15 | WP1a, WP2 |
  | WP16 | WP4a, WP15 |
  | WP17 | — |

  WP8's examples must pass `b17c check`, and they also run through WP7 once it exists. The critical path is computed from this table rather than written by hand. To the Phase 2 gate it runs WP1a, WP2, WP3, WP4a, WP16, WP5, WP6, WP8, WP11. WP4b, WP10 and WP15 are each one step off it.
- **Why:**
  - **WP4 and WP5:** vacuity checks, witnesses and mutant rejection all run on the verifier, so as written WP4 and WP5 depend on each other.
  - **WP11:**
    - the differential and performance rewards run emitted code (WP7);
    - the in-context baseline needs the manual (WP8, D8);
    - tasks enter the curriculum only after vacuity checks (WP4b).
  - **WP8:** the manual documents error codes from WP5 and WP6.
  - **WP13:** classifying a spec diff takes implication proofs (WP5).
- **Touches:** Work packages; Specification layer.

## D22 · Definitions get separate spec and implementation hashes · Accepted (refined by D45)
- **Date:** 2026-10-26
- **Decision:**
  - **Hashes:** each definition has a spec hash, covering its signature, contracts, effects and cost, and an implementation hash, covering its body plus its own spec hash.
  - **References:** bodies refer to callees by spec hash.
  - **What's left out:** the definition's own name is excluded from the hash, and local binders are de Bruijn-indexed.
  - **Recursion:** mutually recursive definitions hash as one group, and each member is addressed as (group hash, index).
  - **Tagging:** every hash carries a prefix for its kind (spec, implementation or group) and a format version.
  - **Node IDs:** a node ID is a stable definition ID assigned at creation plus a child-index path. Labels like `loop0` and abbreviated hashes are for display only.
  - **Proof cache:** the key covers the implementation hash, the spec hashes of its dependencies, the canonical query (interface 11, D27), and the full verification configuration. That configuration is the `b17c` and prelude versions, the solver hash and options, and the seeds and budget.
- **Why:** As written, the identity scheme breaks in four ways:
  - one body edit rehashes every transitive caller;
  - recursion makes hashes circular;
  - renaming a definition changes its hash, contradicting "renames never break references";
  - node IDs built from hashes can't survive edits.

  A cache key without the verification configuration would reuse verdicts after a solver or prelude change.
- **Touches:** Program representation; Interfaces 1 and 3; Verification model (incremental and cached); D2.

## D23 · What a verdict means · Accepted (refines D7)
- **Date:** 2026-10-26
- **Decision:** A goal passes when it's proven under the canonical seed and under N shuffled seeds. N and the resource budget live in the manifest. Solving is single-threaded, and the solver's version and every option are pinned. Each supported platform gets its own pinned solver build, whose hash goes in the trusted base report. A golden-verdict suite runs on every supported platform, and a platform is supported only while its verdicts match.
- **Why:** Z3's resource count is reproducible only with the same binary and options, binaries differ by platform, and shuffling seeds changes solver behaviour. "Same verdict on any machine" therefore needs a defined verdict and checked agreement between platforms.
- **Touches:** Design principles (Determinism); Verification model; D7.

## D24 · Solver-trusted results get their own level until the kernel exists · Accepted (refines D6)
- **Date:** 2026-10-26
- **Decision:** Until the kernel exists:
  - **Levels:** a module whose goals are all discharged, some only by the solver, is reported as **L3-S**, not L3. L3 requires every goal to be kernel-checked.
  - **The report:** the trusted base report lists each solver-trusted goal by node ID.
  - **The gym:** solver-discharged goals earn the 0.80 reward tier, recorded as provisional. The anti-hacking rule "the kernel, not the solver, signs the final verdict" is suspended.

  Release builds always reject `admit` and `assume`, whatever the manifest says.
- **Why:** Reviewers report that known SMT-to-kernel proof reconstruction, lean-smt for one, doesn't yet cover sequences or multisets, and the worked example needs both (not yet verified). L3 means "full functional correctness proven". A separate label keeps that meaning honest while the kernel is missing.
- **Touches:** Verification model (levels); Training environment (reward table, anti-hacking rules); Interfaces 4 and 5; D6.

## D25 · The trusted base report lists goals instead of counting them · Accepted
- **Date:** 2026-10-26
- **Decision:** WP5 owns the report, and WP7 adds the backend fields. The report:
  - lists axioms and solver-trusted, admitted and brittle goals by node ID;
  - records the input and lockfile hashes;
  - records the `b17c`, prelude and solver versions, the solver hash (D23), the backend toolchain (D18) and the target triple;
  - gives a verification level per module.
- **Why:** Counts can't tell apart two builds with different admitted goals. The fields come from WP5 and WP4, not WP7. And the example's `x86_64-sysv` doesn't describe an arm64 Mac.
- **Touches:** Interfaces 5; Interop, packages and the trusted base; WP5; WP7.

## D26 · The manifest and lockfile move to Phase 0 · Accepted
- **Date:** 2026-10-26
- **Decision:** WP2 owns the manifest and lockfile schemas. WP13 keeps the registry and spec-diff versioning.
- **Why:** Phase 1 already needs verification levels, `allow_admit`, budgets (D23) and dependency pins, but WP13 is a Phase 3 package.
- **Touches:** Interfaces 4; WP2; WP13; D9.

## D27 · Interfaces needed before the Phase 2 gate are added, and all interfaces are versioned · Accepted
- **Date:** 2026-10-26
- **Decision:** Six interfaces are added:

  | Interface | Contents | Owner |
  |---|---|---|
  | 6 | Core terms | WP1a |
  | 7 | Lockfile and capability grants | WP2 |
  | 8 | Query protocol, with result schemas for the five queries | WP6 |
  | 9 | Spec signatures and spec challenges | WP4b |
  | 10 | Interpreter traces | WP15 |
  | 11 | Canonical solver queries: the SMT-LIB form of each goal | WP5 |

  Every interface carries a version and a status of Draft or Frozen. Interfaces for the fact-preserving IR and for kernel certificates are added when WP12 and WP1b start.
- **Why:** Work packages may only exchange the artifacts listed in Interfaces, but these six pass between pre-gate packages without being defined. "Start once frozen" can't be checked without a status. The later interfaces would only be guesses today.
- **Touches:** Interfaces; How to use this spec; Work packages.

## D28 · Unowned work gets owners · Accepted
- **Date:** 2026-10-26
- **Decision:**
  - **WP15, the reference interpreter (Phase 0):** depends on WP1a and WP2. Done when it passes WP1a's conformance tests. It also serves `simulate`, witness examples and WP7's differential tests.
  - **WP16, the core spec library:** depends on WP4a and WP15. It holds `sorted`, `multiset`, `take`, `last`, and integer order with its laws. Done when every entry has witness examples that the reference interpreter confirms. Vacuity checks on these entries run later, in WP4b.
  - **WP17, the baseline harness:** no dependencies. It holds the frozen task set, CLI adapters for `claude -p` and `codex exec`, prompts, recorded model and CLI versions, metrics, a retry and rate-limit policy, and result files that record every agent output. Done when the seed tasks run on stock Dafny through both CLIs and two checks pass:
    - re-verifying the recorded outputs reproduces their verdicts exactly;
    - a fresh rerun lands within a stated tolerance of the original pass rates, since hosted models don't produce the same output twice.

    It becomes the core of WP11.
  - **Signing** moves into WP4b.
  - **`b17c view` and `b17c prof`** are deferred.
- **Why:** The done-when tests of WP5, WP6, WP7 and WP11 depend on this work, and no package owns it.
- **Touches:** Work packages.

## D29 · The worked example is corrected and specialized to integers · Accepted (capacity clause superseded by D35; amended by D114)
- **Date:** 2026-10-26
- **Decision:** For B17-0, `merge_sorted` takes `&[int]` and returns `Vec<int>`. The generic version returns when generics do, and it requires `T: Copy` and an `Ord` with stated laws (total and transitive) and a pure, terminating comparison. Both versions also make these changes:
  - require that `len(a) + len(b)` fits in the index type;
  - state that allocation failure aborts, as in Rust, and list it under the header's failures;
  - add `capacity(out) >= len(a) + len(b)` as a loop invariant;
  - state in the core semantics that `and` and `or` short-circuit;
  - narrow "nothing aliases" to "`out` aliases neither input";
  - drop the vectorization claim.
- **Why:** As written, the example has six problems:
  - **Ownership:** it moves a `T` out of a shared borrow, which the spec's own ownership rules reject.
  - **Order laws:** the else branch and sortedness need laws that `Ord` doesn't state.
  - **Failures:** the header's "failures: None" ignores overflow and allocation failure.
  - **Reallocation:** "push never reallocates" is unproven without the capacity invariant. Capacity is at least the requested amount, as with Rust's `Vec::with_capacity`, not exactly it.
  - **Index safety:** it relies on short-circuit evaluation the semantics never states.
  - **Vectorization:** the merge's data-dependent branch blocks it.
- **Touches:** Worked example; Type system; WP4 and WP5 done-when tests.

## D30 · Asymptotic cost proofs and information-flow labels are deferred · Accepted
- **Date:** 2026-10-26
- **Decision:** Before the Phase 2 gate, `b17c` doesn't verify asymptotic bounds such as `O(n log n)`.
  - **Allowed:** specs may state exact operation or allocation counts, such as "at most `len(a) + len(b)` comparisons", and agents prove them with ghost counters.
  - **Not proven:** asymptotic `cost` clauses are parsed and measured only.
  - **Information-flow labels:** deferred.
- **Why:** Proving asymptotic bounds for imperative code with arbitrary comparisons is still research-grade; RAML-style analysis targets functional code. Noninterference needs relational verification or a proven-sound type system.
- **Touches:** Type system; Specification layer (resource contracts); Worked example (`cost`).

## D31 · The Phase 2 gate also compares against a model trained on Dafny · Accepted
- **Date:** 2026-10-26
- **Decision:** For the Phase 2 gate, the same base model is also trained on Dafny with equal compute. The gym-trained Babel-17 model must beat that model as well as off-the-shelf models.
- **Why:** As drawn, the gate compares a trained model with untrained ones, so a win could come from training alone rather than from the language.
- **Touches:** Roadmap (Phase 2 gate); WP11; Success metrics.

## D32 · Success-metric baselines are re-measured on our own harness · Accepted
- **Date:** 2026-10-26
- **Decision:** The Success metrics baselines are re-measured on our own harness (WP17), on the same tasks with current models (D13), rather than quoted from papers.
- **Why:** Reviewers report two problems with the quoted figures, neither verified yet. The vericoding figures (82/44/27%) count a task as solved if any model solved it; the best single model scores about 67.5/30.9/17.9%. And 2026 agentic Dafny results exceed 90% on DafnyBench. Measuring on our own harness settles the question either way.
- **Touches:** Success metrics.

## D33 · B17-0's canonical form is also its core language · Accepted
- **Date:** 2026-10-27
- **Decision:** In B17-0, the canonical S-expression form is the core language, so there is no separate surface syntax to elaborate. WP3 is a checker, not an elaborator, until a richer surface exists.
- **Why:** One representation means one parser, one printer and one thing to hash (D22). An elaborator earns its place only once there is something to elaborate.
- **Touches:** Program representation; Interfaces 1 and 6; WP2; WP3; `docs/b17-0.md` §2.

## D34 · Runtime integers are i64, with every range proven · Accepted
- **Date:** 2026-10-27
- **Decision:** Runtime integers are `i64`, and every arithmetic result's range is a proof goal. Ghost integers are unbounded `int`. `i64 <: int` holds in ghost context only, and runtime code has no implicit conversions.
- **Why:** This matches safe Rust (D18) and the "checked integers" of D20, and it keeps contracts mathematical.
- **Touches:** Type system (numeric domains); `docs/b17-0.md` §3, §4, §7.

## D35 · No vector capacity in B17-0 · Accepted (supersedes D29's capacity clause only)
- **Date:** 2026-10-27
- **Decision:** B17-0 has no vector capacity. D29's `capacity(out) >= len(a) + len(b)` invariant waits for allocation bounds (D30), and `vec-with-capacity` is dropped from the subset. D29's other clauses stand.
- **Why:** Capacity only matters for the "push never reallocates" performance claim, which needs allocation bounds that D30 defers.
- **Touches:** D29; D30; Worked example; `docs/b17-0.md` §1, §11.

## D36 · Ownership without lifetimes · Accepted (refined by D69 and D72)
- **Date:** 2026-10-27
- **Decision:**
  - Vectors are owned and move.
  - Slices are shared borrows scoped to a single call; they can't be stored or returned.
  - There is no `&mut`.
  - In-place algorithms take ownership of a vector and return it.
- **Why:** This gives aliasing freedom with no lifetimes to infer, and it lets the verifier treat every collection as a plain sequence value, which is D17's simpler-encoding gain. `rustc` re-checks all of it once Phase 1 emits Rust (D18).
- **Touches:** Type system (ownership); `docs/b17-0.md` §5.

## D37 · Division truncates toward zero · Accepted
- **Date:** 2026-10-27
- **Decision:** `/` and `%` truncate toward zero in both runtime and ghost context, as in Rust, rather than the Euclidean division Dafny uses. Both carry Rust's two panic cases as proof goals: a zero divisor, and −2^63 divided by −1.
- **Why:** The meaning stays the same from contract to emitted code (D18).
- **Touches:** `docs/b17-0.md` §7, §8.

## D38 · seq-build bounds its index · Accepted
- **Date:** 2026-10-27
- **Decision:** `(seq-build n (fn (i) e))` checks e with `0 <= i < n` assumed.
- **Why:** This is the first language change driven by a measured agent failure. In WP17, Codex's first attempt at `reverse` failed in 6 of 6 samples on exactly this point in Dafny.
- **Touches:** `docs/b17-0.md` §7.

## D39 · A def implements a named spec and never restates it · Accepted
- **Date:** 2026-10-27
- **Decision:** A `def` names the `spec` it implements and never repeats its contracts. Tasks give agents the frozen spec, so agents can't weaken contracts by construction.
- **Why:** This replaces the generated `_Check` wrapper the Dafny harness needs, and it matches D4: people sign specs, not implementations.
- **Touches:** Specification layer; `docs/b17-0.md` §1, §10.

## D40 · Every path returns or panics · Accepted (refined by D77)
- **Date:** 2026-10-27
- **Decision:** Every path through a `def` ends in `return` or `panic`, and early returns are allowed. `(return e1 ... en)`, one expression per declared result, is the only way to exit with results.
- **Why:** "One way to say it", while still allowing the early returns agents write naturally in search loops.
- **Touches:** `docs/b17-0.md` §7, §9.

## D41 · No shadowing · Accepted (refined by D66 and D109)
- **Date:** 2026-10-27
- **Decision:**
  - Item names are unique within a module, except that a `spec` and its `def` share one name.
  - Local names are unique within their item and never reuse an item name.
- **Why:** This gives every name in a diagnostic exactly one meaning.
- **Touches:** `docs/b17-0.md` §2.

## D42 · Ported tasks state integer ranges, in both languages · Accepted
- **Date:** 2026-10-27
- **Decision:** Tasks ported to B17-0 state explicit integer ranges, and their Dafny baseline versions take the same preconditions.
- **Why:** That keeps the two task sets aligned, so the comparison measures the language rather than different specs. The extra goals are what Bet 1 claims costs agents little.
- **Touches:** WP10; WP17; Success metrics; `docs/b17-0.md` §10.

## D43 · A spec may declare several results · Accepted (refined by D74)
- **Date:** 2026-10-27
- **Decision:**
  - A spec may declare several results, returned together by `(return e1 ... en)` and bound by `(let ((x T) ...) (call ...))`.
  - A result list isn't a value, so B17-0 still has no tuples.
- **Why:** Owned-in, owned-out algorithms that also compute something need it. `partition`, which returns its vector and a boundary, is the seed example.
- **Touches:** `docs/b17-0.md` §2, §7, §8.

## D44 · WP1a freezes when WP3's checker agrees with the suite · Accepted
- **Date:** 2026-10-27
- **Decision:**
  - `docs/b17-0.md` and `suite/` stay at version 0.1, Draft. They freeze, completing WP1a, once WP3's checker agrees with every tier 0 label in the suite: each accept program passes tier 0, and each reject program with a tier 0 code fails with exactly that code.
  - WP2, WP3 and WP15 start from the draft. If building them shows the draft is wrong, a new decision fixes the draft before the freeze.
  - `E-PROOF-*` labels and the proof goals of accept programs stay checked by review until WP5's verifier exists. They don't hold up the freeze.
- **Why:** So far the labels have been checked only by review. A checker that runs the suite is their first mechanical test, and freezing before it would turn every mislabel it finds into a superseding decision.
- **Touches:** WP1a; WP2; WP3; WP15; D16; D21 (WP2, WP3 and WP15 depend on WP1a's draft, not its freeze); `docs/b17-0.md`; `suite/README.md`.

## D45 · What a B17-0 hash covers · Accepted (refines D22; refined by D78 and D92)
- **Date:** 2026-10-27
- **Decision:** D22 applied to B17-0's four item kinds.
  - **Spec and def:** the spec hash covers the `spec` item. The implementation hash covers the spec hash and the `def` item.
  - **Lemma:** its statement is a spec and its proof an implementation. The spec hash covers the lemma without its `decreases` and `body`. The implementation hash covers the spec hash and `(lemma _ (decreases e)? (body stmt*))`.
  - **Ghost-fn:** a ghost-fn's body is its meaning, so it has only a spec hash, covering the whole item. This refines D22, which gives every definition two hashes. Editing a ghost-fn rehashes every spec that mentions it, so their definitions and callers are verified again.
  - **References:** every use of another item's name (a ghost-fn call, or a `call` of a spec or lemma) is replaced by that item's spec hash in D46's text form. An item's own name is replaced by `_` wherever it appears, so a recursive ghost-fn needs no hash of itself. B17-0 rejects mutual recursion (`E-TERM-002`), so D22's recursion groups don't arise yet.
  - **Binders:** parameters, results, locals and `forall`, `exists` and `fn` variables are numbered from 0, in the order they occur in a preorder, left-to-right walk of the definition (the spec then the def, or the whole lemma).
    - Each binder, and every use that resolves to it under §2's scoping, is replaced by `$k`. That includes plain names, `borrow`, and the targets of `set`, `set-idx`, `push` and `ghost-set`.
    - A lemma's proof keeps the whole lemma's numbers, so its first local comes after the statement's binders.
    - These are de Bruijn levels rather than indices. With no shadowing (D41) they identify the same terms, and they need no scope depth.
  - **Hashed bytes:** the item's canonical bytes (§2) after these replacements, with no line ending. `_`, `$k` and hashes can't be names, so no replacement collides with a name.
  - **Example:** the suite's `abs` hashes these two lines:
    - `(spec _ (params ($0 i64)) (returns ($1 i64)) (requires (> $0 -9223372036854775808)) (ensures (>= $1 0) (or (== $1 $0) (== $1 (neg $0)))) (effects))`
    - `(def _ (body (if (< $0 0) (return (neg $0)) (return $0))))`

    `fib`'s ghost-fn hashes `(ghost-fn _ (($0 int)) int (requires (>= $0 0)) (decreases $0) (body (if (< $0 2) $0 (+ (_ (- $0 1)) (_ (- $0 2))))))`.
  - **One spec per spec hash:** once every other tier 0 check passes, a last check computes provisional spec hashes and rejects two specs in one module with the same one (`E-TYPE-002`). Otherwise two defs that implement identical specs would be indistinguishable to their callers' implementation hashes. Lemmas and ghost-fns may coincide: a ghost-fn's hash already covers its body, and which proof of a lemma is used doesn't change any meaning. A program's hashes are defined only once it passes tier 0, including this check.
  - **Left out:** the module name and the header. B17-0 has no module hashes, since nothing imports a module yet (D9, D26).
  - **Core library:** `sorted` and `in_i64` (§9) are ordinary ghost-fns in a prelude module that `b17c` ships, and references to them hash like any other. `sorted` is §9's text. `in_i64` is `(ghost-fn in_i64 ((x int)) bool (body (and (<= -9223372036854775808 x) (< x 9223372036854775808))))`.
  - **`docs/b17-0.md`:**
    - §2's "Canonical bytes put each item on one line, and they are what D22 hashes" ends instead "and D45 hashes them after replacing names";
    - §9's `E-TYPE-002` row gains "or a spec identical to another up to names";
    - the suite gains a reject program for it.
- **Why:**
  - **Exact bytes:** D22 fixes the properties a hash must have, but not B17-0's bytes, and WP2 is done only when "content hashes match across machines".
  - **Lemmas:** splitting them like specs means a proof edit doesn't re-verify the definitions that use the lemma.
  - **Core library:** hashing it like user code avoids a format change when WP16 grows it.
  - **The duplicate rule:** references by spec hash are what keep a body edit from rehashing every caller (D22). The price is that a spec hash must name one def per module.
- **Touches:** D22; interface 1; WP2; WP3; WP16; `docs/b17-0.md` §2, §9; `suite/`.

## D46 · B17-0 hash format · Accepted
- **Date:** 2026-10-27
- **Decision:**
  - **Function:** SHA-256, as the design spec's interface 1 already says.
  - **Text form:** `spec0:` or `impl0:` (kind, format version, colon) followed by 64 lowercase hex digits. Every hash written anywhere uses this form, including D45's replaced references. B17-0 is format version 0.
  - **Preimages:** `‖` is concatenation, the prefixes and hash text are ASCII, and D45's hashed bytes are UTF-8.
    - spec hash = SHA-256(`spec0:` ‖ hashed bytes of the spec part)
    - implementation hash = SHA-256(`impl0:` ‖ spec hash text ‖ one space ‖ hashed bytes of the implementation part)
  - **Check:** a golden file lists the hashes of every item in `suite/accept/`, and a test recomputes it, so any machine that reproduces the file matches. The test also checks that:
    - renaming a local or an item leaves every hash unchanged;
    - editing a def's body or a lemma's proof changes only that definition's implementation hash;
    - editing a ghost-fn changes the spec hash of every spec that mentions it.
- **Why:** The prefix is the kind and version tag D22 asks for. Putting it in the preimage also keeps a spec hash from ever equalling an implementation hash. The checks turn D22's failure cases into tests.
- **Touches:** D22; interface 1; WP2.

## D47 · Canonical bytes: the module line holds the header, and no newline ends them · Accepted
- **Date:** 2026-10-27
- **Decision:** §2 says canonical bytes put each item on one line, but not where the module line, the header and the closing paren go, or whether a newline ends the bytes. Canonical bytes are:
  - line 1: `(module NAME (header (purpose STR) (invariants STR) (failures STR))`;
  - then each item on its own line, in source order, with no indentation;
  - the module's closing paren ends the last line, and no newline follows it.

  A module with no items is a single line.
- **Why:** The header isn't an item, and keeping it on the module's line makes the first line identify the module and its signed prose. "No trailing whitespace" read strictly excludes a final newline. D45 hashes items without the module's name, header or line endings, so this layout changes no hash; it fixes the bytes `b17c` prints and the round-trip tests compare.
- **Touches:** WP2; D45; `docs/b17-0.md` §2.

## D48 · Only four whitespace characters, and no comments · Accepted
- **Date:** 2026-10-27
- **Decision:**
  - Tokens are separated by space, tab, line feed and carriage return. Any other character, including a byte-order mark or a non-ASCII space, is an error outside strings.
  - B17-0 has no comments. `;` in §2's grammar block is notation, and `;` outside a string is E-PARSE-001.
  - Input is UTF-8. Diagnostics give a 1-based line and a 1-based column counted in code points, where a tab counts as one column.
- **Why:** §2 doesn't define whitespace or comments. Comments would be dropped by canonicalization, so they'd be lost on every round trip, and agents get nothing from them that the header doesn't give.
- **Touches:** WP2; `docs/b17-0.md` §2.

## D49 · Adjacent list elements need whitespace between them · Accepted
- **Date:** 2026-10-27
- **Decision:** Two adjacent elements of a list must be separated by whitespace, so `(return(+ x 1))`, `(a)(b)` and `(purpose"p")` are E-PARSE-001. Whitespace after `(` and before `)` stays optional.
- **Why:** §2's canonical form always has a space there, and the stricter reading accepts only layouts that differ from canonical bytes in the amount of whitespace, never in whether it's there.
- **Touches:** WP2; `docs/b17-0.md` §2.

## D50 · Strings hold no control characters · Accepted
- **Date:** 2026-10-27
- **Decision:**
  - A string may not contain U+0000–U+001F or U+007F, so a raw newline or tab inside a string is E-PARSE-001.
  - `\"` and `\\` are the only escapes, as §2 says, and any other backslash sequence is E-PARSE-001.
  - Strings aren't Unicode-normalized: their code points are kept as written.
- **Why:** Canonical bytes put each item on one line (§2), which a raw newline inside a string would break, and with only two escapes there's no other way to write one.
- **Touches:** WP2; `docs/b17-0.md` §2.

## D51 · A grammar word used as a name is a parse error · Accepted
- **Date:** 2026-10-27
- **Decision:**
  - Every word in §2's grammar, from `module` to `occurrences`, plus the atoms `bool`, `i64`, `int`, `alloc`, `panic`, `io`, `true`, `false`, `and` and `or`, is E-PARSE-001 wherever the grammar requires a NAME.
  - The core library's names, `sorted` and `in_i64`, are reserved too (§9), but they lex as names because they're called as ghost-fns. Declaring one is E-TYPE-002, checked by WP3.
  - On acceptance, §9's `E-TYPE-002` row reads "reserved" as the core library's names only.
- **Why:** §2 says these words are reserved, while §9's table lists "reserved" under E-TYPE-002. A parser can't tell `(len e)` from a ghost-fn call `(NAME e*)` unless `len` is reserved, so grammar words have to be rejected while parsing. Core library names need name resolution, which is WP3's job.
- **Touches:** WP2; WP3; `docs/b17-0.md` §2, §9's tier 0 table.

## D52 · Effects are listed once each, in grammar order · Accepted
- **Date:** 2026-10-27
- **Decision:** In `(effects EFF*)`, effects appear at most once each, in the order `alloc`, `panic`, `io`. `(effects io alloc)` and `(effects alloc alloc)` are E-PARSE-001.
- **Why:** An effect list is a set. §2's "children in grammar order" read strictly gives each set exactly one spelling, so its spec hash (D45) doesn't depend on how it was written.
- **Touches:** WP2; D45; `docs/b17-0.md` §2.

## D53 · Integer literals: only canonical ones parse, at any size · Accepted
- **Date:** 2026-10-27
- **Decision:**
  - Non-canonical integers are E-PARSE-001: a leading zero (`007`), a `+` sign (`+1`), `-0`, and `(neg INT)` for any literal INT, including `(neg -5)`. §2 calls these not canonical but doesn't say whether they parse; they don't.
  - A literal's size isn't checked when parsing. A ghost `int` literal may exceed i64, and whether a literal fits its type is WP3's job.
- **Why:** If non-canonical input parsed, one program would have several spellings, and canonical bytes would have to rewrite literals. Rejecting it means canonicalization only ever changes whitespace. Ghost integers are unbounded (D34), so rejecting large literals while parsing would wrongly reject valid ghost code. D45's `in_i64` already needs one: it writes 2^63 as `9223372036854775808`.
- **Touches:** WP2; WP3; D34; D45; `docs/b17-0.md` §2.

## D54 · An optional clause is never empty · Accepted
- **Date:** 2026-10-27
- **Decision:** `(requires)` and `(ensures)` with no expressions are E-PARSE-001 in a `spec` or `lemma`. When there's nothing to state, the clause is omitted. The required clauses `(params)`, `(returns)` and `(effects)`, and a lemma's or def's `(body)`, may still be empty. A ghost-fn's `(body e)` holds exactly one expression.
- **Why:** As written, `(requires e*)?` allows both an empty clause and a missing one, so one spec would have two canonical forms and two spec hashes (D45). The suite uses neither empty form.
- **Touches:** WP2; D45; `docs/b17-0.md` §2.

## D55 · Terms nest at most 128 deep · Accepted
- **Date:** 2026-10-27
- **Decision:** A module whose lists nest more than 128 deep, counting the module itself, is E-PARSE-001. Integer literals have no digit limit (D53).
- **Why:** §2 sets no limit, so the parser's real limit was Python's recursion depth, which varies by platform and by caller. A program could then parse, hash or print on one machine and fail on another, which D46's "hashes match across machines" rules out. A fixed limit makes every machine accept the same programs. 128 leaves room for the recursive printer, checker, hasher and tree comparison; at 253 levels, comparing two trees already overflowed. The deepest suite program nests 13 deep. Found by Codex's review of the parser.
- **Touches:** WP2; D46; `docs/b17-0.md` §2.

## D56 · Interface 10: interpreter traces and outcomes · Accepted
- **Date:** 2026-10-27
- **Decision:** Interface 10, version 0.1, Draft. D27 names it without giving its contents; these are its contents.
  - **Trace:** the values `print` produced, in execution order across all calls. B17-0 has no other observable effect, so nothing else is traced. Every outcome carries the trace up to where the run stopped.
  - **Outcomes:** §8's three, plus two outside §8:
    - `ok(results)`, one value per declared result (D43);
    - `panic(message)`;
    - `err(reason, node, detail)`. The reason is the §9 family whose goal rules the error out: `OVERFLOW` for `+`, `-`, `*` and `neg`; `DIV` for a zero divisor, `MIN / -1` or `MIN % -1`; and `BOUNDS` for `idx`, `set-idx` or a negative `seq-build` length;
    - `contract(kind, clause, node, detail)`, only when checking (D57);
    - `limit(steps | depth, node)` (D59).

    Every outcome also lists the clauses checking couldn't evaluate (D58).
  - **Nodes:** an item's kind and name, the child-index path from the item's form, and the source line and column, written `def succ/2.1.1@13:15`. The path is D22's. The item stands in for D22's stable definition ID until one exists.
  - **Order:** expressions evaluate left to right (§7), so `err` reports the first operation that fails. `set-idx` evaluates its index and then its value, then checks the index. `return` evaluates every result before checking any `ensures`.
  - **Text form:** a `print V` line per trace entry, then an `unchecked KIND CLAUSE at NODE` line per unevaluated clause, then one outcome line:
    - `ok V...`;
    - `panic "S"`;
    - `err REASON at NODE: detail`;
    - `contract KIND CLAUSE at NODE: detail`;
    - `limit steps|depth at NODE`.

    Values are B17-0 terms: decimal integers, `true` and `false`, and `(seq-lit ...)`.
  - **Refusals:** some runs can't go on, and those raise an error instead of returning an outcome:
    - the def doesn't exist;
    - an argument isn't a value of its parameter's type;
    - a call reaches a spec with no def (calls are modular, so such a program can pass tier 0);
    - a name is undefined, so the program doesn't pass tier 0.
  - **CLI:** `b17c/interp.py` takes each argument as a closed B17-0 expression evaluated in ghost context, so `(seq-lit 1 2 3)` passes a sequence. It prints the text form and exits 0 on `ok`, 1 on any other outcome, and 2 when the run can't start or is refused.
- **Why:** WP7's differential tests compare the interpreter with the Rust Phase 1 emits (D18). A Rust binary shows its prints and how it ended, and nothing else, so that is what a trace holds. `err`'s reasons are §9's families, so a concrete failure names the goal the verifier should have failed to discharge. Child-index paths survive reformatting, which line numbers don't.
- **Touches:** D22; D27 (interface 10); WP7; WP15; `docs/b17-0.md` §8.

## D57 · What checking evaluates, and what a contract outcome reports · Accepted
- **Date:** 2026-10-27
- **Decision:** With checking off, the interpreter is §8: ghost code is erased and lemma calls do nothing. With checking on, it also evaluates the following in ghost context, where integers are unbounded and division truncates (D34, D37):
  - **Each call of a def or ghost-fn:**
    - its `requires` in order (`PRE`);
    - then, at a recursive call, 0 ≤ callee measure < caller measure (`TERM`). §7 states this goal under the callee's `requires`, so the measure is evaluated only once they hold. Each half is checked whenever its own values are known, so 0 ≤ callee measure is checked even when the caller's measure is unknown.

    The call's frame is entered before its `requires` run. A recursive call inside a ghost-fn's own `requires` is therefore a recursive call too. A call with the same arguments as a call still in progress can't descend, and is `TERM` at once rather than an endless recursion.
  - **Each `return`:** every result first, then the `ensures` in order, with the parameters at their entry values and the results bound (`POST`).
  - **Each loop:**
    - the invariants on entry (`INV-ENTRY`);
    - the measure ≥ 0 at the start of each iteration whose condition holds (`TERM`);
    - after each normal pass, the invariants (`INV-KEEP`), then the measure strictly below its value at that iteration's start (`TERM`).
  - **Ghost statements:** `assert` (`ASSERT`), `ghost-let`, `ghost-let-mut` and `ghost-set`.
  - **Ghost-fn calls:** as for any call, then the body. When a ghost-fn's `requires` is unknown (D58), the call is unknown and the `requires` is recorded as unchecked. Ghost-fns are pure, so results are memoized by argument; a recursive call still checks its measure when its value is already known.
  - **Lemma calls:** the arguments, then the lemma's `requires` (`PRE`) and its `ensures` (`POST`, the lemma's claim at those arguments). The body never runs.
  - **Ghost expressions' own goals:** an index, `take`, `drop`, `last` or `seq-build` length out of range (`BOUNDS`), and a zero divisor (`DIV`).

  The first check that fails ends the run with `contract(kind, clause, node, detail)`:
  - kind is the §9 family the run refutes;
  - clause is the false expression, or for an undefined expression, the clause or ghost-fn body it sits in;
  - node is where the check happened: the call, `return`, loop, `assert` or undefined expression, or the def itself for its `requires` on entry.
- **Why:** Each check is one of §9's goals at a concrete state, so a contract outcome is a counterexample to that goal, named the way the verifier names it. Checking a lemma's claim where it's called gives WP16's witness examples something to run, and its proof stays the verifier's job. Memoizing ghost-fns changes no result and makes recursive specs such as `fib` linear to evaluate.
- **Touches:** WP15; WP16; `docs/b17-0.md` §7, §9.

## D58 · A quantifier is evaluated only over a range read off its guard · Accepted (refined by D102, D125 and D126)
- **Date:** 2026-10-27
- **Decision:**
  - **Guard:** a `forall`'s guard is G when its body is `(=> G P)`. An `exists`'s guard is its body, when that's an `and`. Nested `and`s are flattened into a list of conjuncts in evaluation order.
  - **Order:** binders take values in declaration order. Each `int` binder's range is worked out once the binders before it have values. A `bool` binder ranges over `false` and `true`.
  - **Bounds:** only G's leading conjuncts that can't fail give bounds. The first conjunct that might fail ends the list, because it might fail at a point that a later conjunct rules out. A conjunct that can't fail is a comparison whose sides are each either an unassigned binder or an expression that mentions none and is defined here, such as `(len a)`, or else a conjunct that mentions no unassigned binder and is defined here. Among those:
    - `(op x E)` and `(op E x)`, where x is an `int` binder and op is `<`, `<=`, `>`, `>=` or `==`, bound x by E's value;
    - the same with E another unassigned binder y relate x and y, and bounds pass along such relations until none changes, as in `sorted`'s i < j < `(len s)`;
    - any other such conjunct bounds nothing. If it's false, the guard holds nowhere.

    Once the conjuncts read so far admit no point, the rest aren't read, because evaluation would never reach them.
  - **Evaluation:** a binder without a finite lower and upper bound makes its part of the quantifier unknown. Otherwise the body is evaluated at every point in range, even after the result is decided, so an undefined point is always found. A point out of range makes G false at a conjunct that can't fail, so skipping it changes nothing and hides nothing. Every point costs fuel (D59), so a range too large to search ends the run with `limit`.
  - **Unknown:** any operation with an unknown operand is unknown. `and`, `or` and `=>` with an unknown left operand are unknown, and their right operand isn't evaluated, since the left may guard it. A quantifier is false (`forall`) or true (`exists`) when a point decides it, and otherwise unknown if any part was. A clause that comes out unknown is neither assumed true nor reported false. The run goes on, and the outcome lists it once per clause and node as `unchecked(kind, clause, node)`.
- **Why:**
  - **The brief:** WP15's brief asks for exactly this: evaluate a quantifier only when each binder's range can be read off its guard, and never treat it as true otherwise.
  - **Leading conjuncts only:** a bound taken from a later conjunct, or a quantifier that stopped at its first witness, could pass a clause that is undefined at a point it skipped. An independent review found both in a first version.
  - **Coverage:** the rule covers every quantifier in the suite except `dedup_sorted`'s "same elements" clauses, which range over every `int`. Its `ensures` and third invariant are listed as unchecked on every run.
  - **Unknown left operands:** not evaluating the right operand costs a little precision, since `(and unknown false)` is unknown rather than false, but it never evaluates a guarded expression outside its guard.
- **Touches:** WP15; WP16; `docs/b17-0.md` §7, §9; `suite/accept/dedup_sorted.b17`.

## D59 · Runs are bounded by fuel and call depth · Accepted
- **Date:** 2026-10-27
- **Decision:**
  - **Fuel:** a run has 1,000,000 steps by default. Each statement executed and each expression evaluated costs one step, in runtime and ghost code alike.
  - **Depth:** a run allows 1,000 nested def and ghost-fn calls by default.
  - **Outcome:** running out of either ends the run with `limit(steps)` or `limit(depth)` at the node being run. Neither is an outcome of §8, since the run didn't finish.
  - **Settings:** both are arguments of `run()`, and the CLI's `--fuel N` sets the first.
- **Why:** With checking off, nothing stops a loop whose measure doesn't drop. A checked run can meet a quantifier box too large to search. Steps and calls count the same way on every machine, so a run stops at the same node everywhere. A timeout wouldn't, and neither would Python's own recursion limit, which varies with platform and caller (D55's reasoning, applied to runs). The interpreter raises Python's limit in proportion to the depth limit, so the depth limit always stops a run first.
- **Touches:** WP7; WP15; D55.
## D60 · Ported ranges are stated per step · Accepted
- **Date:** 2026-10-27
- **Decision:**
  - §10's porting rule keeps its aim, that every value a task computes fits in i64, but states it per step: for each loop step, the value that step computes fits, written in the terms the step uses.
  - For `sum`: `(forall ((i int)) (=> (and (<= 0 i) (< i (len a))) (in_i64 (+ (sum_of (take a i)) (idx a i)))))`.
  - The prefix form `(forall ((i int)) (=> (and (<= 0 i) (<= i (len a))) (in_i64 (sum_of (take a i)))))` is replaced.
  - `fib`, `power`, `sum` and `prefix_sums` change their `requires` this way, and under D42 so do their Dafny versions when M3's task set is built. Given each ghost-fn's definition, both forms admit exactly the same inputs.
- **Why:** the goal spike (`b17c/goals.py`) found that three of these four accept programs can't prove their loop step's overflow goal without a hint. The fourth, `fib`, proves it only after 8,130 quantifier instantiations, using half the 10M-unit budget. That is a search the solver happened to win, and likely to fail under D23's shuffled seeds.
  - **The cause:** the goal at `(+ s (idx a i))` needs the prefix precondition at i + 1. The program never mentions that term before the step, so the solver never instantiates the precondition there.
  - **A hint also works,** such as `(assert (== (sum_of (take a (+ i 1))) (+ s (idx a i))))`. But it's the kind of solver hint the suite forbids (`suite/README.md`), and the kind of hand-written step §9 promises agents won't need.
  - **With the step form,** all four prove every goal with no hint, in a fraction of the budget.
  - **Under D23's shuffled seeds,** measured with 10 seeds:
    - **The prefix form is luck:** `fib`'s goal held under 7 of 10 seeds, then under all 10 after an unrelated encoding change (D61's `contains` facts). `power`'s went from 0 to 2 of 10 with the same change.
    - **The step form holds** under all 10 seeds, in both encodings. `fib`'s goal takes 9 quantifier instantiations and 21,542 units, against 4,333 and 1.74M for the prefix form.
- **Alternatives:**
  - Keep the rule and expect one unfolding `assert` per loop. That puts the cost on every agent in every task, against Bet 1.
  - Have the verifier instantiate range preconditions at the next index. That needs a heuristic with no principled trigger, and it risks matching loops.
- **Touches:** D42; `docs/b17-0.md` §10; `suite/accept/` `fib`, `power`, `sum` and `prefix_sums`; the ported-ranges table in `suite/README.md`; WP10.

## D61 · §9's encoding: axiomatized sequences, division by a variable through its truncation facts, and a resource budget · Accepted (refined by D103, D105, D106 and D108)
- **Date:** 2026-10-27
- **Decision:** for WP5 and interface 11, and replacing §9's line "vectors, slices and seqs become SMT sequences":
  - **Sequences:** vectors, slices and seqs are an uninterpreted sort per element type, and §9's background facts, with triggers, are their only axioms. SMT-LIB's sequence theory isn't used.
  - **The prefix step fact,** `take s (i + 1) = concat (take s i) (seq-lit (idx s i))`, is instantiated at each `take` term the generator creates. As a trigger, it would loop.
  - **Division:** `/` and `%` by a divisor that isn't a literal are uninterpreted, with D37's truncation facts as axioms: a = b·q + r, |r| < |b|, and r has a's sign. Only queries that use them include them. A literal divisor keeps an exact, linear definition.
  - **Budget:** each goal runs under a resource budget, never a time limit (D23).
  - **Recursive ghost-fns:** each one's defining equation is an axiom that holds only under its `requires`. The ghost-fn's own goals, including its termination goal, are checked without that axiom.
  - **`contains`:** besides its definition (§9's Membership fact), it gets the facts that follow from it directly: over `concat` it is `or`, a one-element sequence contains only its element, and the empty sequence contains nothing.
- **Why:** measured on the suite with the spike.
  - **Z3's sequence theory** timed out on 9 of the 20 accept programs. A five-line version of `find`'s invariant step timed out at 60 s; with the axiomatized sort it proves in 0.01 s. The axioms are also exactly §9's promise: "the whole of what a proof may use".
  - **`gcd`'s invariant** timed out while `%` was defined by multiplication, which is nonlinear. With the truncation axioms it proves at once. Their nonlinear term slows every query that contains it, so only queries that need them get them.
  - **Wall-clock limits** made `dedup_sorted` pass or fail depending on machine load. Under a 10M-unit budget the results are stable. The most any proved suite goal needs is 4.86M, for `fib` (see D60); the next most is 0.84M.
  - **`contains`:** with only its definition, `dedup_sorted`'s invariant and `ensures` held under 6 and 7 of 10 shuffled seeds, because each proof had to find a witness index. With the derived facts, all 25 of its goals hold under every seed. The facts follow from §9's, so they change how fast a proof is found, not what can be proved.
  - **Recursive definitions:** a recursive definition given unconditionally could be contradictory where it doesn't terminate, as in `(+ (bad n) 1)`, and a contradiction proves every goal, including the termination goal that should catch it. Under its `requires` and left out of its own goals, the definition is consistent whenever its termination goal holds, and a definition that doesn't terminate fails that goal. Found while probing the spike's soundness.
- **Touches:** `docs/b17-0.md` §9 (Encoding); D17; D23; interface 11; WP5.

## D62 · For B17-0, the spec language is WP1a's, and WP4a ends when WP1a freezes · Accepted
- **Date:** 2026-10-28
- **Decision:**
  - **The spec language:** B17-0's spec language is the module header and the `spec`, `ghost-fn` and `lemma` items of `docs/b17-0.md`, with §7's well-formedness rules: clauses are checked in order, and ghost-fns are well-defined and terminate. WP4a adds nothing to it for Phase 1.
  - **Deferred:** the spec-layer features the design spec lists that B17-0 lacks each wait for what they need.
    - **Frame conditions** aren't needed. Under value semantics and ownership (D36), a def can change only what it owns, and an in-place algorithm returns what it changed (§5).
    - **Data-type invariants and refinement links** wait until B17-0 has data types (§11).
    - **Resource contracts** wait under D30.
  - **Done when:** WP1a freezes (D44), and WP5 discharges the well-formedness goals of every suite spec. The goal spike already discharges them.
  - **D21's table:** wherever a WP depends on WP4a, it depends on WP1a instead. That covers WP4b, WP5, WP6, WP10 and WP16.
    - The critical path to the Phase 2 gate becomes WP1a, WP2, WP3, WP16, WP5, WP6, WP8, WP11.
    - WP16, the core spec library, can start now: its other dependency, WP15, is merged.
- **Why:**
  - D21 split WP4 so that a spec language would exist before the verifier. B17-0 already has one.
  - Every feature it's missing needs a language change that Phase 1 doesn't plan, or isn't needed at all.
  - Keeping an empty WP4a on the critical path would hold up WP16 and WP5 for nothing.
  - When B17-0 gains data types or cost bounds, a new decision reopens WP4a for them.
- **Touches:** D21; D30; WP4a; WP4b; WP5; WP6; WP10; WP16; `docs/roadmap.md`.

## D63 · Interface 11 and the proof cache · Accepted (level rule refined by D80)
- **Date:** 2026-10-28
- **Decision:**
  - **Interface 11, version 0.1, Draft:** a goal's canonical query is the SMT-LIB 2 text `b17c` sends to Z3, in this order:
    - the versioned prelude: D61's axioms and the encoding's definitions;
    - the declarations and ghost-fns this goal uses, and the ghost-fns those use, in generation order;
    - the goal's assumptions;
    - the negated goal;
    - `(check-sat)`.

    Then every name `b17c` generated is renamed `k!0`, `k!1`, … in order of first occurrence. These names are constants, bound variables, ghost-fn parameters and ghost-fn symbols. Variables a loop iteration forgets are declared in order of first assignment, not by name. So alpha-equivalent definitions (D45) send byte-identical queries, and an edit elsewhere in the module doesn't change a goal's query. The canonical query is exactly what is solved, and what is cached.
  - **Cache key:** SHA-256 over:
    - a format tag;
    - the hash of the goal's definition: the spec hash for spec, ghost-fn and lemma-statement goals, and the implementation hash for def and lemma-proof goals;
    - the sorted spec hashes of the items that definition refers to;
    - the canonical query;
    - D22's configuration: `b17c`, which is the hash of the generator's source until there are releases; the prelude, which is the hash of its text and `core.b17`; the solver, which is its version and the SHA-256 of its resolved binary and the `libz3` beside it; the budget; and the number of shuffled seeds.

    Parts are length-prefixed before hashing.
  - **Cache entries:** each holds a verdict and the resource units spent across every seed, stored under `.b17c/cache/` in the working tree, which git ignores.
    - A verdict follows D23: proved under the canonical seed and every shuffled seed, or brittle.
    - Only verdicts reached within the resource budget are cached. A wall-clock timeout or a process error depends on the machine, so it's solved again next time.
    - Entries are published atomically, and an unreadable entry counts as a miss.
  - **Goal identity:** a goal is named by its D56-style node ID, followed by the node ID of the contract clause it checks, for a `PRE` or `POST` goal or a loop's measure drop. A node checked more than once, as a loop condition is on entry and at each iteration, is numbered `#2`, `#3` and so on.
  - **Report:** the module's trusted base report (D24, D25; WP5 owns it, and WP7 adds the backend fields) records:
    - the input's hash (SHA-256 of its canonical bytes), and the lockfile's hash, which is `null` until B17-0 has imports;
    - the configuration above;
    - the level: L3-S when every goal is proved by the solver (D24), L2-S when only the runtime-safety goals are (`BOUNDS`, `OVERFLOW`, `DIV`, `PRE` and `TERM`), and otherwise below L2;
    - the solver-trusted, brittle, failed and admitted goals, by goal identity;
    - the core library's laws and the prelude version, as the axioms the goals rest on.
- **Why:**
  - **The key:** D22 names the key's ingredients but not how they're combined.
  - **Renaming:** making the query invariant under renaming extends D22's "renames never break references" to proofs, so a renamed definition reuses every proof.
  - **Trimming each query** to what it uses makes D22's invalidation exact. Measured on a two-function module: a callee's body edit re-verifies only the callee, and a spec edit re-verifies its callers too. Trimming changed no verdict on the suite or the core library.
- **Touches:** D22–D25; D27 (interfaces 5 and 11); D45; D56; WP5; WP7.

## D64 · Babel-17 is an all-purpose language for agents · Accepted
- **Date:** 2026-10-28
- **Decision:**
  - **The goal:** Babel-17 is an all-in-one, general-purpose language for AI agents to write. Its scope is every kind of program: services and command-line tools, applications and their user interfaces, data pipelines, scripts and machine learning, as well as verified algorithms. An agent shouldn't need another language for any part of a program.
  - **Breadth through verification levels:** every module is written in Babel-17 and held to the verification level its spec supports. The levels run from L0 (typed, effect-checked and memory-safe) and L1 (contracts present and tested) to L3 (full functional correctness proved against its spec, or L3-S while the solver is trusted, D24). Code whose intent can be stated precisely is proved. Code whose intent can't, such as a layout that must look right, is held to L0 or L1.
    - L0 and L1 arrive with B17-1, so no domain is shut out for lack of a precise spec.
    - How a goal a module doesn't prove behaves below L2, for example as a runtime check, is decided with B17-1.
  - **Other languages are a bridge.** The Rust backend (WP7) and calls into C, Rust or Python let Babel-17 work alongside existing code. Wrapped libraries are replaced by verified ports over time, as the design spec's "wrap, then replace" says.
  - **Design gaps:** the design spec lacks several features that general-purpose code depends on. Each gets its own decision when evidence calls for it (D14, D20):
    - closures and higher-order functions;
    - interfaces or traits, for code that works over many types;
    - asynchronous I/O;
    - a user-interface model;
    - tensors and automatic differentiation.
  - **Benchmarks beyond algorithms:** task sets for applications, pipelines and machine learning join the algorithm sets, and steer which features come first (D14).
  - **Unchanged:** the language still grows from B17-0 in subsets, each added on evidence (D20), and the phases keep their order.
- **Why:**
  - It's the owner's goal for the language.
  - Bet 1 holds that the explicitness and proof effort that confine verified languages to a niche cost agents little. If M3 bears that out, that cost stops limiting where Babel-17 is used. The other limits remain: hard domains, missing features and libraries, which this decision and the roadmap list.
  - Verification levels let one language serve code with precise specs and code without them. Without them, Babel-17 would stay confined to the domains Dafny serves.
  - Recording the goal lets later design decisions be judged against it.
- **Touches:** D14; D20; Summary; Type system; Verification model; Standard library; Training environment; WP7; WP10; WP11; `README.md`; `docs/roadmap.md`.

## D65 · The language grows in subsets alongside the phases, and B17-1 is part of Phase 1 · Accepted (WP4a clause refined by D79)
- **Date:** 2026-10-28
- **Decision:**
  - **Two tracks:** the phases build the toolchain, and the language grows alongside them in subsets: B17-0, B17-1 and on. Each subset takes B17-0's path:
    - a decision on its scope;
    - spec text and a labelled suite;
    - the interpreter, checker and verifier extended to it;
    - a freeze once the checker agrees with every tier 0 label (D44).
  - **B17-1 is part of Phase 1.** It adds what `docs/b17-0.md` §11 assigns it: generics beyond integers, tuples, data types and nested collections. It also adds verification levels L0 and L1, and decides how a goal that isn't proved behaves below L2 (D64). Its exact scope is its own decision, made after B17-0 freezes.
    - **WP10:** its AlgoVeri ports wait for B17-1, since most AlgoVeri tasks need tuples or data types. The seed tasks don't.
    - **M3:** it can start on B17-0's tasks and add B17-1's when B17-1 freezes.
    - **WP4a:** B17-1's scope decision reopens it for data-type invariants and refinement links, as D62 foresees.
    - **The Phase 1 gate** becomes: B17-1 is frozen, and every ported benchmark task, B17-1's included, verifies end to end and runs as emitted Rust (D18). So WP7 emits B17-1 too.
    - **The critical path:** WP11 depends on WP10 (D21), which now needs B17-1 for its AlgoVeri ports. That adds a second path of the same length: WP1a, WP2, WP3, WP16, WP5, B17-1, WP10, WP11.
  - **Later subsets** cover the rest of D64's scope. Benchmarks set their order (D14), within the prerequisites §11 names, and growth continues past Phase 4 until that scope is covered.
    - **From §11:** mutable borrows, floats, strings and maps; mutual recursion, which waits for group hashing (D22); and vector capacity, which waits for allocation bounds (D30).
    - **From D64:** closures and higher-order functions, interfaces or traits, asynchronous I/O, a user-interface model, and tensors with automatic differentiation.
    - **Effects** for files, network and time.
  - **The standard library** the design spec describes grows with the subsets: collections, numerics, text, parsers, cryptography and time. Each subset's scope includes the library entries it makes expressible.
  - **Task sets beyond algorithms** (D64) are built as the subsets that can express them arrive.
  - **WP11's curriculum** covers every domain the language has reached by the Phase 2 gate.
- **Why:**
  - **No schedule for growth:** D64 sets the destination, but the phases only schedule tooling, so nothing said when the language itself grows.
  - **Why B17-1 in Phase 1:** WP10 needs it for AlgoVeri-class tasks. D64 also needs L0 and L1 early, so that domains without precise specs aren't shut out.
  - **Why later subsets stay unscheduled:** finding which features help agents is what the benchmarks are for (D14, D20).
- **Touches:** D14; D18; D20; D21; D22; D30; D44; D62; D64; WP1a; WP4a; WP7; WP10; WP11; M3; `docs/b17-0.md` §11; `docs/roadmap.md`; `README.md`.
## D66 · Locals are scoped to their block, and results share the parameters' names · Accepted (refines D41)
- **Date:** 2026-10-28
- **Decision:**
  - A local is visible from its declaration to the end of the innermost `block`, loop body or `if` branch that declares it. A branch is a single statement, so a `let` that forms a whole branch is visible nowhere after it. Using a local outside that range is `E-TYPE-002`, as for any undefined name.
  - D41's uniqueness still covers the whole item: two locals may not share a name even in separate blocks.
  - A spec's results take part in D41 with its parameters, so a result may not share a name with a parameter or another result (`E-TYPE-002`). A def's locals may still reuse result names (§2).
- **Why:** §2 says names are unique within an item, and that results are in scope only in `ensures`, but not where a local stops being visible. Without block scoping, `(if c (let y i64 1) (block)) (return y)` would read a local that only one path declares. A parameter and a result with the same name would make `ensures` ambiguous.
- **Touches:** WP3; D41; `docs/b17-0.md` §2.

## D67 · A name of the wrong kind is a type error · Accepted
- **Date:** 2026-10-28
- **Decision:**
  - **Wrong kind, `E-TYPE-001`:**
    - an item used as a value, such as `(return g)` for a ghost-fn g;
    - a spec or lemma called as `(NAME e*)`;
    - a ghost-fn called with `(call ...)` in ghost code;
    - a parameter, local or binder called as either.

    In runtime code, any ghost-fn call is `E-GHOST-002`.
  - **No item or binding by that name:** `E-TYPE-002`.
  - **A def with no spec:** reported once (`E-TYPE-002`). Its body isn't checked, since the spec supplies its parameters and results, and calls to it aren't either (D78).
- **Why:** §9 files undefined names under `E-TYPE-002` but says nothing of names that exist with the wrong kind. Treating those as type errors keeps "undefined" meaning undefined. Checking an orphan def's body would report every parameter it uses as undefined, which is one error cascading into many.
- **Touches:** WP3; `docs/b17-0.md` §9's tier 0 table.

## D68 · Which types are well-formed · Accepted
- **Date:** 2026-10-28
- **Decision:**
  - **Element types:** a `(vec T)` or `(ref (slice T))` holds `bool` or `i64` (§3). A `(seq T)` or `(multiset T)` holds `bool`, `i64` or `int`, so collections never nest (§11). Anything else is `E-TYPE-001`.
  - **Binders:** `forall` and `exists` bind `int` or `bool` only (§7), so an `i64` binder is `E-TYPE-001`.
  - **Ghost types in runtime places:** `int`, `(seq T)` and `(multiset T)` are `E-GHOST-002` as a spec's parameter or result type, or as the type of a `let`, `let-mut` or a call's result binding.
- **Why:** §3 gives the element types of vectors and §11 rules out nested collections, but neither names a code. A malformed type is a type error. A well-formed ghost type in a runtime place is §9's "ghost type in runtime context".
- **Touches:** WP3; `docs/b17-0.md` §3, §7, §11.

## D69 · Slices are spec parameters, and borrows are def-call arguments · Accepted (refines D36)
- **Date:** 2026-10-28
- **Decision:**
  - **Slice types:** only a spec's parameters may have one. Anywhere else is `E-OWN-002`: a result, a `let`, a ghost local, or a ghost-fn's or lemma's parameter or result.
  - **Borrows:** `(borrow v)` may appear only as an argument of a def call, whose parameter is a slice. Anywhere else, including a lemma call's arguments and ghost code, is `E-OWN-002`. The borrowed variable must be a live vector (`E-OWN-001`, or `E-TYPE-001` if it isn't a vector).
- **Why:** §3 calls slices "parameters only" and §5 lets a borrow "appear only as a call argument", without saying which parameters or which calls. Ghost code already views a vector as a `(seq T)` (§3) without a borrow, so the strict reading costs nothing.
- **Touches:** WP3; D36; `docs/b17-0.md` §3, §5.

## D70 · Ghost typing: integers, literals and multisets · Accepted (subtyping clause superseded by D107)
- **Date:** 2026-10-28
- **Decision:**
  - **Arithmetic:** ghost arithmetic and `neg` produce `int` (§7's Arith-G), and `int` isn't an `i64`. So a ghost local, ghost-fn result or parameter declared `i64` takes only an `i64`-typed expression, such as an `i64` variable, and `(ghost-let g i64 (+ x 1))` is `E-TYPE-001`.
  - **Literals:** an integer literal takes its type from its context (§4):
    - in runtime code it is an `i64` and must fit in i64 (`E-TYPE-001`, D53);
    - in ghost code it is an `int` of any size, unless its destination is `i64`, where it must fit.
  - **Subtyping:** it is exactly §3's. In particular `(multiset T)` has none, so `(== (multiset a) (multiset (seq-lit 1)))` with `a` a vector of `i64` compares `(multiset i64)` with `(multiset int)` and is `E-TYPE-001`.
  - **Sequence operations:** `len`, `idx`, `take`, `drop`, `last`, `contains` and `occurrences` take sequences (vectors, slices or seqs), never multisets.
  - **Element types left open:** an empty `seq-lit`, and a `(vec-new)` whose context fixes no element type, take one from wherever they're used, and are never an error on their own.
    - An element read from one, by `idx` or `last`, takes its destination's type, which can't be a collection (D68). With no destination, it's an integer: `int` in ghost code and `i64` in runtime code.
- **Why:** §3 lists the subtyping rules exactly, and these are the readings that add no rule of their own. Covariant multisets and implicit `int`-to-`i64` narrowing would both be new rules.
- **Touches:** WP3; D34; D53; `docs/b17-0.md` §3, §4, §7.

## D71 · Comparing collections is ghost-only · Accepted
- **Date:** 2026-10-28
- **Decision:** `==` and `!=` on vectors, slices, seqs or multisets in runtime code are `E-GHOST-002`.
- **Why:** §7's Cmp rule allows equality on collections in ghost context only. That makes it a ghost-only operation, which is the case §9's table files under `E-GHOST-002`.
- **Touches:** WP3; `docs/b17-0.md` §7, §9.

## D72 · A vector appears in at most one argument · Accepted (refines D36)
- **Date:** 2026-10-28
- **Decision:** §5's rule 7 counts arguments. A vector variable may appear in at most one of a call's arguments, and in at most one of a return's expressions, however it appears there: owned, borrowed, or only read, as in `(len v)`. So `(call g (borrow v) (len v))` and `(return v (len v))` are `E-OWN-005`. Several appearances inside one argument count as one, as in `(+ (idx v 0) (len v))`. Lemma calls are ghost and aren't counted.
- **Why:** The rule says "at most once among a call's arguments, whether owned or borrowed", which on the strict reading covers any appearance. Counting per argument keeps the rule about aliasing between arguments. It matches Rust, which rejects `f(v, v.len())` and `(v, v.len())`.
- **Touches:** WP3; D36; `docs/b17-0.md` §5, §7.

## D73 · An owned vector argument is a variable · Accepted (refined by D109)
- **Date:** 2026-10-28
- **Decision:** An argument for a `(vec T)` parameter must be a variable, which then moves (§7). `(vec-new)`, a `seq-build` or any other expression in that place is `E-OWN-006`.
- **Why:** §7 says "An owned vector argument must be a live variable, which then moves." `E-OWN-006` is already the code for a vector expression of the wrong form. A program writes `(let-mut v (vec i64) (vec-new))` first and passes `v`.
- **Touches:** WP3; `docs/b17-0.md` §7.

## D74 · A call's results are always bound · Accepted (refines D43)
- **Date:** 2026-10-28
- **Decision:** `(call f ...)` as a statement is only for a callee with no results, which means a lemma or a spec that returns nothing. When f's spec declares results, they must be bound by `(let ((x T) ...) (call f ...))`, one name per result, and dropping them is `E-TYPE-001`.
- **Why:** §7 binds results "one name per declared result". Never dropping them means an owned vector can't be lost by accident, and a result list stays something only a call's `let` can hold (§8, D43).
- **Touches:** WP3; D43; `docs/b17-0.md` §7.

## D75 · Which statement changes which binding · Accepted
- **Date:** 2026-10-28
- **Decision:**
  - `set`, `set-idx` and `push` change runtime locals, and `ghost-set` changes ghost locals. Targeting the other kind is `E-GHOST-001`, since it would let ghost and runtime state mix.
  - Changing a binding that can't change is `E-OWN-003`: a parameter (of a spec, lemma or ghost-fn), a `let` or a `ghost-let`.
  - In a lemma body, `(return e ...)` with values is `E-GHOST-003`, like any other runtime statement there.
- **Why:** §5 rule 5 and §7 give the mutability rules for runtime locals, and §7 says ghost statements "act on ghost locals only", but neither names a code for crossing between the two.
- **Touches:** WP3; `docs/b17-0.md` §5, §7.

## D76 · A loop body leaves vectors exactly as it found them · Accepted
- **Date:** 2026-10-28
- **Decision:** §5's rule 6 applies both ways. A loop body whose normal end leaves an outer vector moved that was live at its start is `E-OWN-004`, and so is one that leaves an outer vector live that had moved before the loop, by giving it a new value with `set`. Vectors the body declares itself aren't outer.
- **Why:** After the loop, the vector's state would depend on how many times the body ran, which is what "in the state it found it" rules out.
- **Touches:** WP3; `docs/b17-0.md` §5, §7.

## D77 · A loop may always end, and unreachable code is still checked · Accepted (refines D40)
- **Date:** 2026-10-28
- **Decision:**
  - For `E-RET-001`, every `while` may end normally, whatever its condition, so a def body that ends with a loop needs a `return` or `panic` after it.
  - Statements after a `return` or `panic` in the same block are checked for names and types as usual, but being unreachable isn't an error.
- **Why:** Tier 0 doesn't reason about values. Rust makes the same choice for `while true`.
- **Touches:** WP3; D40; `docs/b17-0.md` §7.

## D78 · One diagnostic per error · Accepted (refines D45)
- **Date:** 2026-10-28
- **Decision:**
  - **No cascades:** an expression that fails a check takes on a type compatible with anything, so code that uses it doesn't report again.
  - **Names declared wrongly:** an item name declared twice, a core library name declared again (D51), or a def with no spec, is reported once, at the later declaration. Uses of that name, as a value or a callee, aren't checked, since which declaration they mean is unclear. A local declared twice keeps the binding already in scope.
  - **Moves:** a moved vector's first runtime use is reported (`E-OWN-001`), and later uses aren't. A vector repeated in one call or return is reported once (`E-OWN-005`), with no use-after-move report on top.
  - **Effects:** each effect a spec leaves out is reported once, at the first statement that has it (`E-EFF-001`).
  - **Recursion:** `E-TERM-001` is reported at each recursive call. `E-TERM-002` is reported once per group of mutually recursive items, a strongly connected component of the call graph, at its first call by position.
  - **Duplicate specs:** D45's check runs last, only once nothing else has failed, and its `E-TYPE-002` is placed at the later spec. `hashing.HashError` names the two specs. `hashing.hashes` hashes each spec after the items it mentions, so a long chain of references doesn't overflow Python's stack, whatever D55 says about one item's nesting.
- **Why:** The task asks for every independent error and none that merely follows from another. Positions on every diagnostic make the output usable until WP6 defines node IDs.
- **Touches:** WP3; WP6; D45; D55; `b17c/hashing.py`.

## D79 · B17-1 adds data types, tuples, collections of any type, and ghost sets and maps · Accepted (refines D65)
- **Date:** 2026-10-28
- **Evidence:** a survey of the frozen preambles and signatures of the 64 AlgoVeri tasks in `gym/tasks/algoveri/`.

  | Group | Tasks | What they need beyond B17-0 |
  |---|---|---|
  | Already B17-0 | 14 | Nothing. `longest_common_subsequence` takes `seq<char>`, ported as `i64`, as AlgoVeri's own tries store characters. |
  | Quantified sequences | 11 | Quantifiers over sequences: a sort's permutation witness, or an optimum over every selection, as in the knapsacks |
  | Pairs | 2 | Tuples, nested sequences |
  | Optional results | 2 | `Option`, nested sequences |
  | Graphs | 13 | Records holding nested sequences, tuples for weighted edges, `Option`, quantified paths; ghost sets and maps for matchings and flows |
  | Trees | 22 | Recursive data types, `Option` of them, `match`; ghost sets and maps for their views |

  - **Generics:** `Option<T>` is the only generic declaration, in 22 tasks. No task has a generic method, function or predicate outside a data type. The one inside, `lca`'s `Option.is_some`, tests a constructor.
  - **Invariants:** all 37 tasks with data types state their invariants as ghost predicates in `requires` and `ensures`, such as `well_formed(g)` and `node.is_segment_tree()`. None declares a subset type, a class invariant or a refinement link. Dafny's `nat`, in 3 tasks, is an `int` at least 0, which a port states in its `requires` (D42).
  - **Sets and maps:** 25 specs use them, all in ghost code.
    - **Sets:** membership, the empty set, singletons, union, difference and intersection. The six trie and ternary search tree tasks define their views by comprehension over all sequences, so those sets can be infinite (Dafny's `iset`). Only `max_matching` counts a set's elements.
    - **Maps:** the empty map, update, lookup, membership of a key, and union.
    - **At run time:** Claude's verified solutions from the hard run declare a runtime set in 2 tasks, `kruskal` and `prim`, both of visited vertices, which a `(vec bool)` covers. None declares a runtime map.
- **Decision:** B17-1 is B17-0 plus the following. The spec text fixes the exact forms.
  - **Data types:** `(data NAME (T*) (CTOR (FIELD type)*)+)`, a sum of products.
    - **Recursion:** a data type may contain itself, also through another type, as a trie node holds a vector of optional nodes. Mutually recursive data types wait with mutual recursion (§11).
    - **Building and reading:** a constructor call `(CTOR e*)` builds a value. `match` takes it apart, and must name every constructor. `(is CTOR e)` tests a value's constructor. `(field e FIELD)` reads a field, with a new runtime-safety goal family, `FIELD`: e was built by a constructor that has that field. Reading a field e lacks is `err` (§8). All of them work in runtime and ghost code.
  - **Generics:** data types take type parameters. Specs, defs, ghost-fns and lemmas don't, since no task needs it. The core library declares `(option T)`, with constructors `none` and `some`.
  - **Tuples:** `(tuple T1 ... Tn)` for n ≥ 2. Tuple values are built from their components, and read with `match` or a component projection by literal index.
  - **Collections of any type:** `vec`, `seq` and `multiset` take any well-formed element type, so collections nest and hold tuples and data.
  - **Runtime and ghost types:**
    - **Runtime types:** `bool`, `i64`, a vector of a runtime type, and a tuple or data type whose components are all runtime types.
    - **Ghost types:** every other type, such as a data type with an `int` field. They're used only in ghost code, as `int` and `seq` are.
    - **Slices** stay a spec's parameters only, so no other type contains one (D69).
  - **Ghost sets and maps:**
    - **Sets:** a set type whose sets may be infinite, with membership, the empty set, insertion, union, difference, intersection and comprehension over a binder. `set` is already a statement, so the spec text names the type. Counting elements is left out: `max_matching`, the only task that counts, states its matching as a sequence of distinct edges.
    - **Maps:** finite maps, with the empty map, update, lookup, membership of a key and union. Looking up a key outside the map is a ghost `BOUNDS` goal, as an index out of range is.
  - **Quantifiers** bind values of any type ghost code can use, not just `int` and `bool`. The spec text fixes which, as D68 does for B17-0.
  - **Copying and moving:** a runtime tuple or data type is copied when every type inside it is copied and it isn't recursive. Otherwise it moves, as a vector does.
  - **Places, still without lifetimes:**
    - **What a place is:** an index, a tuple projection or a field read names a place inside a value.
    - **Reading:** reading a copied value through a place copies it. A moving value can only be read further through, under `len`, `idx`, a projection, a field read or `is`, or viewed in ghost code. It's never moved out of its place.
    - **Taking a value out:** `replace` takes the moving value out of a place in a `let-mut` local and leaves a new one there, as Rust's `std::mem::replace` does.
    - **Updating:** `set-idx` takes a place in a `let-mut` local too, so a nested vector is updated where it sits.
    - **`match`:** it takes an owned value, whose fields move into the arm's names, or a value of a copied type.
    - **Borrows:** they stay as B17-0 has them: shared slices of vectors, as def-call arguments. Borrowing a data value waits for `&mut` and in-place borrows (§11).
  - **Termination:** measures stay integers. A built-in ghost `(rank e)` gives each data value an `int` at least 0 and greater than the rank of every value inside it, so recursion down a tree uses `(decreases (rank t))`.
  - **Equality:** on tuples and data it's structural, and ghost-only, as on collections (D71). Runtime `==` stays on `bool` and `i64`.
  - **Still out:** strings and characters, floats, runtime sets and maps, generic functions, `&mut`, mutual recursion and vector capacity stay where §11 and D65 put them.
- **WP4a stays done.** This refines D65, which has B17-1's scope decision reopen WP4a for data-type invariants and refinement links. B17-1 adds neither, since every surveyed task states its invariants as predicates in its contracts. A later decision reopens WP4a when a task needs an invariant that holds across a module's operations, such as an abstract type with a hidden representation.
- **Toolchain:**
  - **Extended to B17-1:** the interpreter, checker and verifier. B17-1 freezes under D44, as B17-0 did.
  - **Verifier:** it encodes tuples and data types as SMT-LIB datatypes, which Z3 supports natively, sets as arrays to `Bool`, and `rank` by axioms.
  - **Interpreter:** checking evaluates a quantifier only over a range read off its guard (D58), so a quantifier over sequences, sets or maps stays unknown there.
  - **WP7:** it emits data types as Rust enums, with recursive fields boxed.
- **Why:**
  - **Evidence for every feature:** each one is needed by tasks the survey counts, and 50 of the 64 tasks need at least one. The survey finds nothing else a task's contract needs, apart from counting a set's elements.
  - **Type parameters on data types alone** cover `Option` and keep every function monomorphic.
  - **Places** give nested reads and updates without lifetimes, as B17-0's slices do. Nothing a place names outlives the expression that uses it.
  - **Runtime types exclude ghost types and slices,** so a runtime value never holds a borrow or an unbounded integer.
  - **Ghost-only sets and maps** cover every spec that uses them. The solutions' runtime uses are dense indices.
  - **Leaving out set cardinality** spares the encoding its axioms for the sake of one task, whose matching a sequence states as well.
  - **`rank`** keeps measures integers, so §7's termination goal doesn't change.
- **Touches:** D20; D36; D42; D58; D62; D65; D68; D69; D71; WP3; WP4a; WP5; WP7; WP10; WP15; WP16; interfaces 1, 6, 10 and 11; `docs/b17-0.md` §8 and §11; `docs/roadmap.md`; `README.md`.

## D80 · Verification levels, and what an unproved goal does below L2 · Accepted (refines D63; refined by D91 and D120)
- **Date:** 2026-10-28
- **Decision:**
  - **Levels are cumulative:**
    - **L0:** the module passes tier 0.
    - **L1:** L0, and every goal is proved or tested (below).
    - **L2:** L1, and every runtime-safety goal (`BOUNDS`, `OVERFLOW`, `DIV`, `FIELD`, `PRE`, `TERM`) in runtime code is proved from proved goals alone (below). It's L2-S while the solver is trusted (D24).
    - **L3:** every goal is proved, so nothing is left to test. It's L3-S while the solver is trusted.
  - **Proved from proved goals:** a proof may assume things that are only tested, and then it doesn't count for L2. What a goal's proof assumes must itself be established this way:
    - the goals before it on its path, since §9 assumes each goal once it's generated;
    - the `ensures` of each def it calls, through that def's `POST` goals;
    - each lemma's claim, through the lemma's own goals.

    WP5 computes this as a closure, and solves a goal again without the assumptions that don't count.
  - **Declared and reached:**
    - **Declared:** a module declares the level it must reach, and `b17c` fails when it reaches less. The declaration goes in the manifest (interface 4, D26) once that exists. Until then it's a command-line option.
    - **Reached:** the trusted base report (D63) records the level reached, and lists each tested goal with the number of inputs that evaluated it. This replaces D63's rule for the level, which looks only at what the solver proved.
    - **Benchmark tasks** require L3-S, and L3 once the kernel checks proofs (D24).
  - **Property tests (L1):** the interpreter, with checking on (D57), runs each def on generated inputs.
    - **Inputs** are drawn for each parameter's type from a fixed seed, and kept when the `requires` hold, so a run is the same on every machine (D23).
    - **Counts are fixed:** a set number of inputs that satisfy the `requires`, from at most a set number of draws.
    - **Failures:** an `err` or a contract outcome is a failure, reported as the goal it refutes (D57).
    - **Limits:** a run that ends in a `limit` (D59) refutes nothing and tests nothing, so the input is dropped, as one whose `requires` fails is.
    - **When a goal counts as tested:** at least one kept input evaluates it, and every evaluation holds. A goal no input reaches, or one that checking can't evaluate, such as a quantifier left unknown (D58), isn't tested, so L1 needs it proved. Lemma bodies never run (D57), so their goals are always proved.
    - **The spec text** fixes the counts and the generator.
  - **Below L2, at run time:**
    - **An unproved `BOUNDS`, `OVERFLOW`, `DIV` or `FIELD` goal in runtime code** guards a state that §8 calls `err`. Emitted Rust aborts there, as safe Rust does on an index out of range, a checked overflow or a zero divisor, so the program stays memory-safe.
    - **The same goals in ghost code** can't abort, since ghost code is erased before it runs. Unproved, they leave the contract they sit in undefined at some inputs, and L1's tests evaluate them like any other goal.
    - **An unproved `PRE` goal** isn't checked. The call runs, its `ensures` may not hold, and any `err` it reaches still aborts.
    - **An unproved `TERM` goal** isn't checked either, so the code may not terminate.
    - **Effects still hold:** leaving `panic` out of a spec rules out `(panic STR)` at every level, since tier 0 checks effects. Below L2, it can't rule out an abort at `err`, which is outside the semantics, like allocation failure (D29). The report lists the goals whose failure would abort.
  - **Contracts are never checked at run time,** at any level. They're ghost code and may quantify over unbounded ranges. Checking `sorted` on each call to a binary search would also change its cost. Below L3, L1's tests exercise them instead.
  - **WP7 keeps its checks at every level:** arithmetic stays explicitly checked and indexing bounds-checked (D18), whatever is proved.
- **Why:**
  - **No domain is shut out:** D64 needs levels below L2 so that a program without a precise spec still gets types, effects, ownership and memory safety.
  - **Proved or tested:** at L1 and above, every goal has one of the two kinds of evidence, and the report says which.
  - **Proofs from proved goals:** without that rule, an L2 module could still abort, through a safety proof resting on an invariant that only tests support.
  - **Aborting on `err`** is what safe Rust already does, so memory safety never depends on a proof.
  - **Unchecked contracts** keep a program's cost the one its code states. The tests check the contracts without that cost.
  - **Fixed seeds and counts** keep D23's rule that results don't depend on the machine.
- **Touches:** D18; D23; D24; D25; D26; D29; D57; D58; D59; D63; D64; D65; interfaces 4 and 5; WP2; WP5; WP7; `docs/roadmap.md`.

## D81 · B17-1's syntax for data types, tuples and match · Accepted
- **Date:** 2026-10-28
- **Decision:**
  - **Data types:** `(data D (A*) (C (F type)*)+)` declares a type with its parameters and constructors. A constructor call is `(C e*)`, the same form as a ghost-fn call.
  - **`match`:** `(match e (case (C x*) X)+)` is an expression or a statement, as `if` is. It has one arm per constructor, in declaration order, with no wildcards and no nested patterns. A missing, repeated or misplaced arm is `E-TYPE-001`. A tuple has one arm, `(case (tuple x+) X)`.
  - **Reading one part:** `(is C e)` tests a constructor, and `(field e F)` reads a field, with a `FIELD` goal unless every constructor has F.
  - **Tuples:** `(tuple e e+)` builds one, and `(get e K)` reads a component, with K a literal.
- **Why:**
  - **One way to write each match:** a fixed arm order and no wildcards mean one canonical form per match, as D47 wants of layout, and an agent can't forget a constructor.
  - **No nested patterns:** they'd need an exhaustiveness check over pattern trees. A nested match does the same job.
  - **The form of a constructor call:** it matches the ghost-fn call agents already write, and the name tells them apart.
- **Touches:** D47; D79; `docs/b17-1.md` §2, §7; interfaces 1 and 6.

## D82 · Types and values have separate namespaces · Accepted (refined by D109)
- **Date:** 2026-10-28
- **Decision:**
  - **Type names:** data types and type parameters are unique within a module. They may not be a built-in type word or the core library's `option`.
  - **Value names:** they follow D41. Constructors are value names, unique among items and constructors.
  - **Field names:** they're unique within one data type, across its constructors, and may repeat across types. `field` looks a field up in its operand's type.
  - **A name may be both kinds,** so a parameter `tree` of type `tree` is allowed, and a single-constructor type may share its constructor's name.
- **Why:** AlgoVeri's ports name parameters after their types (`graph: Graph`), and Dafny's `datatype Graph = Graph(...)` shares a type's name with its constructor. Names here are lowercase only, so one namespace would force renames on every such port. Types and values never appear in the same position, so keeping them apart costs no ambiguity.
- **Touches:** D41; D51; `docs/b17-1.md` §2.

## D83 · Runtime types, copying, well-formed data types and ghost subtyping · Accepted (refined by D104; subtyping clause superseded by D107)
- **Date:** 2026-10-28
- **Decision:**
  - **Runtime types:** `bool`, `i64`, and a vector, tuple or data type whose components are all runtime types, as D79 lists them. A slice is a spec's parameter type only, and never sits inside another type. Every other type is a ghost type. A vector's element is a runtime type.
  - **Copying:** a tuple or data value is copied when every type inside it is copied and its type isn't recursive. Everything else moves.
  - **Well-formed data types:**
    - every data type has a finite value;
    - a data type is applied to as many types as it has parameters;
    - two data types may not contain each other (`E-TERM-002`);
    - a data type never contains itself inside an `iset`, `map` or `multiset`.
  - **Subtyping, in ghost code:** tuples are covariant in their components, as `seq` is. `iset` and `map` have no rule, as `multiset` has none (D70). A data type is covariant in some parameters and invariant in the rest:
    - a parameter is invariant when one of its occurrences in the fields sits inside an `iset`, `map` or `multiset`, or is the argument for an invariant parameter of any data-type application, the type's own recursive ones included;
    - the module's variances are the largest assignment that satisfies this, found by starting with every parameter covariant.
- **Why:**
  - **Runtime types:** D79 asks that no runtime value hold a borrow or an unbounded integer. This is that rule stated over types.
  - **Copying:** it matches what Rust can `Copy`. A recursive type holds a `Box`, which Rust never copies implicitly.
  - **A finite value:** a type with none can't be constructed, and the property-test generator (D88) needs a smallest value to stop at.
  - **Covariance:** `(option i64)` must compare with `(option int)` in specs, which the encoding gets for free, since `i64` and `int` share SMT's `Int`. A parameter used inside a set, map or multiset can't be covariant, or a wrapper around `(map i64 bool)` would pass for one around `(map int bool)`.
  - **No recursion under arrays:** those three are arrays in the encoding (D89), and Z3 has no well-founded datatype that contains itself inside an array.
- **Touches:** D34; D36; D68; D69; D70; D79; `docs/b17-1.md` §3, §5.

## D84 · Places, replace, and what match may take · Accepted
- **Date:** 2026-10-28
- **Decision:**
  - **Places:** a place is a variable, `(idx p i)`, `(get p K)` or `(field p F)`. Reading a copied value through one copies it. A moving value in a place can only be read further, under `len`, `idx`, `get`, `field` or `is`, or in ghost code.
  - **Updating:** `set-idx` and `push` take a place rooted at a live `let-mut` local, and never one through a slice.
  - **Taking a value out:** `(let x T (replace p e))` moves p's value into x and leaves e there. It's allowed only as a `let` or `let-mut` initializer, and it's the only way to move a value out of a place.
  - **`match` in runtime code** takes a variable, which moves when its type does, or an expression of a copied type. Its arms bind the fields as owned locals.
  - **`E-OWN-007`:** a moving value moved out of a place, whether used whole in an owned position or as a `match`'s scrutinee.
  - **Generalized rules:** D72's one-argument rule and `E-OWN-006` now cover every moving value, constructor and `tuple` arguments included.
  - **Moves only in owned positions:** in runtime code, a moving expression other than a variable appears only as an owned position's whole value, or as an argument of a constructor or `tuple` that does. So `if` and `match` expressions and loop conditions never move anything, and a `match` expression's scrutinee has a copied type.
  - **Repeated bodies:** a runtime `seq-build`'s body may not move a variable declared outside it (`E-OWN-004`), as a loop body may not.
  - **The root outlives the value:** in `set-idx`, `push` and `replace`, the indices and value are evaluated first, and the place's root must still be live after them (`E-OWN-001`).
  - **Goals:** `replace` carries the same `BOUNDS` and `FIELD` goals as `set-idx`, for each `idx` and `field` its place passes through.
- **Why:**
  - **No lifetimes:** nested vectors and trees need reads and updates in place. A place lasts no longer than the statement that names it, so none is needed, as D36 intends.
  - **`replace` as an initializer:** binding the old value to a name keeps expressions free of side effects, as in B17-0. Rust's `std::mem::replace` behaves the same way.
  - **Moves at statement level:** move state then never needs joining inside an expression, so the checker tracks moves per statement as B17-0's does.
  - **The other three rules** close holes a review found: a `seq-build` moving one value into every element, `(push (field x kids) x)` moving x into itself, and a `replace` at an unchecked index.
- **Touches:** D36; D72; D73; D76; D79; `docs/b17-1.md` §5, §7; `b17c/check.py`.

## D85 · Ghost sets and maps · Accepted (refined by D107)
- **Date:** 2026-10-28
- **Decision:**
  - **Types:** `(iset T)` is a set that may be infinite, and `(map K V)` a finite map.
  - **Set operations:** `(iset-lit e*)`, `(iset-of ((x T)) e)`, `union`, `diff` and `inter`.
  - **Map operations:** `(map-lit (k v)*)`, `(update m k v)`, `(lookup m k)` with a ghost `BOUNDS` goal that k is a key, and `(union m n)`, where n's value wins on a shared key. Each is typed over `(map K V)`, as `docs/b17-1.md` §7 states.
  - **`contains`** tests membership in a sequence, a set or a map's keys.
  - **Literals** take their element types from their destination when they have one.
- **Why:**
  - **The name `iset`:** `set` is already a statement, and `iset` is Dafny's name for exactly this type, which the ported tries use.
  - **One `contains`:** a single membership word for all three keeps the vocabulary small.
  - **A right-biased union:** it matches Dafny's `+` on maps, which the segment tree tasks use.
  - **Literals from their destination:** without it, `(iset-lit v)` with v an `i64` couldn't be an `(iset int)`, since sets have no subtyping (D83).
- **Touches:** D70; D79; `docs/b17-1.md` §2, §4, §7.

## D86 · A constructor with a boxed field allocates · Accepted
- **Date:** 2026-10-28
- **Decision:** a field is boxed when its type mentions its own data type other than inside a vector. A constructor call has effect `alloc` when its constructor has a boxed field. `tuple`, `match`, `is`, `field`, `get` and `replace` have no effect.
- **Why:** WP7 emits a boxed field as a Rust `Box`, which allocates. A vector already holds its elements on the heap, so a field that reaches its type only through one isn't boxed. An effect says what a function may do (D20), so the constructor carries `alloc` even when the field it fills is `none`.
- **Touches:** D20; D30; D79; WP7; `docs/b17-1.md` §6.

## D87 · rank is height, on every data value · Accepted
- **Date:** 2026-10-28
- **Decision:**
  - **Where it applies:** `(rank e)` is defined for e of any data type, as D79 says. A tuple or any other type is `E-TYPE-001`.
  - **Interpreter:** it computes height. A value with no data value inside it has rank 0, and any other value is one more than the greatest rank among the data values directly inside it, reached through tuple components and sequence elements.
  - **Verifier:** it states only that rank is at least 0, and that a data value reached from a constructor's field, through tuple components and sequence elements, has a smaller rank than the value the constructor builds.
- **Why:**
  - **Agreement:** height satisfies every axiom, so the interpreter and the verifier agree.
  - **Integer measures:** they keep §7's termination goal unchanged (D79).
  - **Every data value:** an LLRB tree recurses on `(option node)`, which isn't itself recursive, so `rank` must reach it too.
- **Touches:** D57; D79; `docs/b17-1.md` §7, §8, §9.

## D88 · The property-test generator · Accepted (refined by D120 and D125)
- **Date:** 2026-10-28
- **Decision:**
  - **Generator:** SplitMix64. Its state starts at the first 16 hex digits after `spec0:` in the def's spec hash (D46), read as an unsigned 64-bit integer. `docs/b17-1.md` §10 gives the exact stream: the order of draws, how each value consumes it, and each type's smallest value.
  - **Counts:** 100 inputs that satisfy the `requires`, from at most 10,000 draws. A draw whose `requires` is unknown is dropped.
  - **Values:**
    - **`bool`:** each value equally likely.
    - **`i64`:** half the time uniform on [−10, 10]; a quarter of the time one of seven boundary values; otherwise uniform over all values.
    - **Vectors:** a length uniform on [0, 8].
    - **Tuples and data:** each part drawn independently. Data takes a constructor chosen uniformly, and at depth 4 its smallest finite value.
- **Why:**
  - **Seeding from the spec hash:** inputs depend only on what the spec says, so editing a body never changes which inputs test it. The same inputs on every machine keep D23's rule.
  - **Small values and boundaries:** they find most contract failures in small programs, and the boundaries catch overflow.
  - **Fixed counts:** they bound a test run's cost, as D59's fuel bounds a run.
- **Touches:** D22; D23; D57; D59; D80; WP15; `docs/b17-1.md` §10.

## D89 · Interface 11 version 0.2 encodes B17-1 · Accepted (refined by D103 and D108)
- **Date:** 2026-10-28
- **Decision:**
  - **Datatypes:** tuples and data types are SMT-LIB datatypes, generic ones parametric.
  - **Sequences:** D61's encoding, instantiated for each element sort a query uses.
  - **Arrays:**
    - multisets are count arrays;
    - sets are arrays to `Bool`, with `iset-of` as a lambda;
    - maps are arrays from keys to `(option V)`.
  - **Equality** is extensional everywhere. Sequences, and values holding them, compare through a per-sort equality predicate that implies SMT equality.
  - **`rank`** is an uninterpreted function per data sort, with D87's axioms.
  - **`match` and `is`:** in each arm, the scrutinee equals its constructor applied to the arm's binders.
- **Why:**
  - **Datatypes:** Z3 decides them natively, and array theory decides the set and map operations, so neither needs laws in the core library.
  - **Maps as arrays to `option`:** `none` outside a map's keys makes array equality map equality.
  - **The sequence equality predicate:** D61's sequences are uninterpreted, so SMT equality alone isn't extensional. Dafny's `Seq#Equal` solves the same problem.
- **Touches:** D17; D61; D63; D79; WP5; interface 11; `docs/b17-1.md` §9.

## D90 · Quantifiers bind only types the encoding states exactly · Accepted
- **Date:** 2026-10-28
- **Decision:**
  - **Allowed binder types:** a binder of `forall`, `exists` or `iset-of` has an exact type. `bool` and `int` are exact; a `seq`, `iset` or tuple is exact when its parts are; a data type is exact when every field type of every constructor is, after substitution, with its own recursive occurrences counting as exact unless reached through a `seq`, where D61's uninterpreted sequences would admit a cyclic value.
  - **Rejected:** any other binder is `E-TYPE-001`, so `i64`, a vector, a slice, a `multiset` or a `map` anywhere inside, a data type's fields included, makes a binder fail. D68's `i64` binder rule is the same rule for B17-0's types.
  - **Ports:** `edmond_karp` and `push_relabel`, which quantify over flows stated as maps, state a flow as a sequence of sequences of `int` instead.
- **Why:**
  - **Soundness:** the encoding admits values outside the rejected types. A map is an array to `option`, so it may have infinitely many keys. An `i64` field shares SMT's `Int`, so `(some 2^63)` is an `(option i64)` there. An `exists` over such a type could be proved with a witness no program has.
  - **Exactness:** the allowed types' values are exactly the encoding's, since datatypes are finite trees, arrays to `Bool` are all sets, and D61's sequences are all finite sequences.
  - **Evidence:** the surveyed specs quantify over sequences in 28 tasks, counting the tries' comprehensions over keys, and over flows in 2 and a matching in 1, which rewrite to sequences. `max_matching` also binds tuple edges, which are exact as `(tuple int int)`.
- **Touches:** D61; D68; D79; D89; WP10; `docs/b17-1.md` §7, §11, §12.

## D91 · L2's closure covers the ghost-fns a proof unfolds · Accepted (refines D80; refined by D120)
- **Date:** 2026-10-28
- **Decision:** a goal's canonical query includes the defining equations of the ghost-fns it uses (D63), and a proof may rest on any of them. It counts for L2 only once every goal of each such ghost-fn counts too: the well-definedness of its `requires`, its measure and its body, and its termination, and likewise, transitively, for the ghost-fns those goals' queries include. WP5 solves a goal again without an equation that doesn't count. This adds a fourth item to D80's list of what a proof may assume, after earlier goals on the path, callees' `ensures` and lemmas' claims.
- **Why:** a ghost-fn is transparent (`docs/b17-0.md` §7), so its equation is an assumption like any other. If its `BOUNDS` or `TERM` goal were only tested, a safety proof resting on it could still be wrong, and an L2 module could abort.
- **Touches:** D63; D80; WP5; `docs/b17-1.md` §10.

## D92 · How B17-1's data items and binders are hashed · Accepted (refines D45; refined by D109)
- **Date:** 2026-10-28
- **Decision:** the format stays version 0 (D46). B17-0's items hash as before, and these rules cover B17-1's new forms.
  - **Data items** have only a spec hash, covering the whole item, as ghost-fns do. Inside one, its own name becomes `_`, its type parameters `$0`, `$1`, … in order, its constructors `#0`, `#1`, … in order, and its fields `.0`, `.1`, … across all its constructors in declaration order.
  - **References:** a data type's name becomes its spec hash H, a constructor H's `#i`, and a field `.k`, wherever they're used.
  - **Binders:** case-pattern names and `iset-of` variables are numbered with D45's other binders.
  - **Namespaces:** names resolve in their own namespace (D82), so a data type and a ghost-fn named alike hash apart.
  - **One data type per hash:** two data items with the same spec hash in a module are `E-TYPE-002`, as two specs are.
- **Why:**
  - **References by hash:** editing a data type then rehashes every spec that mentions it, as editing a ghost-fn does. A layout change must re-verify what depends on it.
  - **Positions for names:** renaming a type, constructor or field changes no hash, as D22 asks of renames.
  - **No coinciding types:** two types identical up to names would get one hash, and the references in specs couldn't tell them apart.
- **Touches:** D22; D45; D46; WP2; `b17c/hashing.py`; `docs/b17-1.md` §2.

## D93 · Interface 3 version 0.1: the diagnostic schema · Accepted
- **Date:** 2026-10-28
- **Decision:** `b17c/agent.py check FILE` prints a JSON array of diagnostics. It lists every tier 0 error or, once tier 0 passes, every goal that isn't proved, and exits 1 when the array isn't empty. Each diagnostic has the design spec's fields:
  - **`code`:** a §9 tier 0 code, or `E-PROOF-` and the goal's family.
  - **`severity`:** always `error`, since B17-0 has no warnings.
  - **`node`:** D56's node ID. For a goal it's D63's goal identity, and for a parse error `module@LINE:COL`.
  - **`message`:** the checker's text, or the goal's family and verdict.
  - **`goal`:** a B17-0 ghost expression over the program's own names:
    - a `BOUNDS`, `OVERFLOW` or `DIV` goal is written out, as `(and (<= 0 i) (< i (len a)))` or `(in_i64 (+ x 1))`;
    - a `PRE` goal is the callee's `requires` at the call's arguments, unless a binder in it would capture an argument's name;
    - a `TERM` goal is `(<= 0 D)` for a loop's measure D, or a recursive call's measure at its arguments below the caller's. The drop across a pass is written `(decreases D)`, the one goal that isn't a B17-0 expression, since B17-0 can't name a value from before the pass;
    - any other goal is the clause it checks, as written.
  - **`counterexample`:** values of every parameter of the goal's item. One the goal doesn't mention takes 0, `false` or the empty sequence, since any value will do. A sequence is a list, or `{len, prefix}` beyond 8 elements.
    - It's offered for failed and unknown goals, found by solving the goal's query with only the prelude axioms its own part mentions.
    - `reproduced` says whether a checked run of the def on those values fails too (D57). It's `null` when no run is possible, as for a goal of a spec.
  - **`context`:** the goal's item and each item it refers to, as `kind name`.
  - **`repairs`:** empty until interface 2's typed edits exist (WP2).
  - **`dependents`:** the later goals of the same item and part whose assumptions include it, since §9 assumes each goal once generated.
  - **`budget_used`:** its resource units across every seed (D63).
- **Why:**
  - **Representations:** the design spec names the fields but not how each is written. These are the ones B17-0 can fill today.
  - **Goals in B17-0 terms:** an agent writes B17-0, not SMT-LIB, and the program's own names let it find the spot.
  - **Counterexamples:** the full prelude's quantifiers keep Z3 from ever answering `sat`, so a failing goal had none to show. That was an open question in the roadmap.
    - Solving against only the axioms a goal mentions finds a model for every one of the suite's 9 proof rejects.
    - The interpreter reproduces 8 of them, and flags the ninth as not reproduced.
    - A model from fewer axioms can be spurious, so it's reported with that check, never trusted alone. The goal's verdict still comes from the full query (D63).
  - **Dependents:** they show which failure to fix first, as the design spec asks.
- **Touches:** D23; D56; D57; D63; interface 3; WP2; WP6; `docs/b17-0.md` §9.

## D94 · Interface 8 version 0.1: the five queries · Accepted
- **Date:** 2026-10-28
- **Decision:** `b17c/agent.py` answers each query with one JSON document. When a query can't run, it exits 2 with `{"error": ...}`.
  - **`obligations FILE NAME`:** every goal of the item, with its node, family, goal, verdict, whether it came from the cache, and its budget.
  - **A query on a file that doesn't parse** is refused, like any query that can't run.
  - **`explain CODE`:** the code's row in `docs/b17-0.md` §9, the list items that state its rule with the code, and the suite's labelled program for it.
  - **`impact FILE CHANGED`:** CHANGED's items replace FILE's of the same kind and name, and the module is verified again.
    - It reports each goal that was proved before and isn't now: first the callers', then the changed items' own. Goals are matched by node path without positions, so moving an item isn't a change (D56).
    - If the change fails tier 0, it reports those errors instead.
  - **`search FILE QUERY`:** QUERY holds one spec, and the candidates are FILE's specs with the same parameter and result types in order.
    - For each candidate, a probe implements the query spec by calling the candidate, and is verified. The probe gets a name none of FILE's items has. A query whose parameter or result names are FILE's items is refused (D41).
    - Its `PRE` goal is that the query's `requires` imply the candidate's. Its `POST` goals are that the candidate's `ensures` imply the query's. Tier 0 checks that the candidate's effects fit the query's.
    - A candidate guarantees the query when every goal of the probe, its spec's included, is proved, or when D45 finds it identical. The others come with the goals or codes that failed.
  - **`simulate FILE NAME ARG...`:** a checked run in the interpreter (D57), with interface 10's outcome as JSON fields, its trace, its unchecked clauses and its text form (D56).
- **Why:**
  - **Search by guarantee is a proof:** a def that only calls the candidate verifies exactly when the candidate meets the query's contract. The verifier already decides that, so search needs no logic of its own.
  - **Impact by re-verification:** the proof cache keys each goal by what it depends on (D63), so only the goals the change touches are solved again.
  - **Examples from the suite:** every code already has a labelled program, which WP3 and WP5 check. WP8's manual can reuse them.
- **Touches:** D45; D56; D57; D63; interface 8; WP6; WP8; `suite/`.

## D95 · How B17-0 lowers to safe Rust · Accepted (extended by D110)
- **Date:** 2026-10-28
- **Decision:** WP7's backend, `b17c/rust.py`, turns each module that passes tier 0 into one Rust crate.
  - **Safety:** the crate carries `#![forbid(unsafe_code)]` and holds no unsafe code (D18).
  - **Erasure:** ghost-fns, lemmas, contracts, invariants, measures and ghost statements are left out, and so are lemma calls, whose arguments never run. The crate runs §8 as the interpreter does with checking off (D57).
  - **Types:** `bool` and `i64` stay themselves, `(vec T)` becomes `Vec<T>` and `(ref (slice T))` becomes `&[T]`. A def becomes a function with its spec's parameters, returning one result as itself and several as a tuple. `(borrow v)` becomes `&v`. Every expression's type is the one WP3's checker gives it (`check.types`), so an element type that a `(vec-new)` leaves open is D70's: its destination's, or `i64`.
  - **Runtime goals:** each of §9's runtime goals is checked where §8 checks it, at every verification level (D80):
    - `+`, `-`, `*` and `neg` use Rust's checked operations;
    - `/` and `%` check for a zero divisor, then for `MIN` by `-1`, and truncate as Rust does (D37);
    - `idx`, `set-idx` and `seq-build` check their index or length.

    A failed check stops the run with the interpreter's `err` outcome: the same reason, node and detail (D56). Rust's own bounds checks stay too (D18).
  - **Evaluation order:** the interpreter's.
    - Operands are evaluated left to right, and `and`, `or` and `=>` short-circuit.
    - `set-idx` evaluates its index, then its value, and then checks the index.
    - `set-idx` and `push` are method calls, so their operands may read the vector they change, as B17-0 allows. Rust's two-phase borrows accept that.
    - `seq-build` computes its elements in order, growing its vector as it goes, so an element's `err` comes before any allocation the length implies.
  - **Names:** a B17-0 name stays as it is in Rust unless Rust reserves it. Then it becomes a raw identifier, such as `r#match`, or `_crate`, `_self` or `_super` for the three that Rust can't write raw. B17-0 names never start with `_`, so these can't clash. Defs live in a module of their own and the crate's helpers in another, so a def may be named `main`, `rt` or `dispatch`.
  - **Literals:** a comparison of two literals gives the first the type `i64`, since Rust would make both `i32`.
  - **Unreachable code:** statements after one that never continues normally (§7's ⊥) are left out. None of them can run, and rustc rejects some of them, such as a use of a vector a `return` moved, which D77 allows.
  - **Lints:** the crate allows the lints valid programs trigger:
    - a helper the module doesn't use, a local or an assigned value it never reads, and a `let-mut` it never sets;
    - `(while true ...)`, and recursion that only a proof bounds;
    - a comparison with an `i64` limit, and a name with two underscores in a row.

    Any other warning is a backend bug, so the self-check builds with warnings denied.
- **Why:**
  - **Every goal at its node:** an unverified program fails where the verifier's goal would fail, with the outcome the interpreter gives. A differential test can then compare whole outcomes, and not only whether a run failed.
  - **WP3's types:** one typing, so the backend can't disagree with tier 0 about an open element type.
  - **Names:** B17-0's grammar admits 43 of Rust's 51 keywords and reserved words as names, such as `type`, `match`, `loop` and `self`. A single `type` parameter would otherwise break a build.
  - **Unreachable code:** D77 makes it legal, and rustc rejects some of it.
  - **The lints:** a fuzz run found `unused_comparisons` on a valid program. Going through rustc's warn-by-default list then found `non_snake_case` too.
- **Touches:** D18; D36; D37; D56; D57; D70; D77; D80; WP7; `docs/b17-0.md` §5, §7, §8.

## D96 · The emitted binary prints what the interpreter prints · Accepted
- **Date:** 2026-10-28
- **Decision:**
  - **Running:** the crate's `main` runs one def. `BINARY NAME ARG...` takes each argument as a canonical B17-0 value of its parameter's type: a decimal integer, `true` or `false`, or a `(seq-lit ...)` of them, with only B17-0's four whitespace characters around it (D48). It prints the run's trace and outcome in interface 10's text form (D56), as `interp.py` does, and exits as `interp.py` does: 0 on `ok`, 1 on `panic` or `err`, and 2 when the run can't start, such as for an unknown def, an argument that isn't UTF-8, or one that isn't a value of its parameter's type.
  - **Batch:** `BINARY --batch` reads one `NAME ARG...` per line of input and prints each run's lines in turn, with a run that can't start as a `refused: why` line.
  - **Stack:** runs get a thread whose stack is 1 GiB, reserved rather than used, which is room for D59's 1,000 nested calls at up to 1 MiB a frame. A run that recurses past what its stack holds aborts, as allocation failure does (§6).
  - **Stopping:** a B17-0 `panic` and every `err` stop the run by unwinding, as safe Rust stops on a failed check (D80), and `main` prints the outcome. Any other Rust panic would be a backend bug: `main` prints `internal error` and exits 3.
  - **Building:** a call to a spec with no def can't be built, so `emit()` refuses the module, unless the call is in code that can't run, which is left out (D95). The interpreter refuses such a run only when it reaches the call (D56). A spec with no def that no def calls is fine.
  - **What the binary doesn't show:** checking (D57) and `limit` (D59). It runs §8 with ghost code erased, and has no fuel or depth limit of its own.
  - **`rust.py --run FILE NAME ARG...`** builds the binary once per source and toolchain under `.b17c/rust/`, which git ignores, evaluates each ARG as `interp.py` does, and runs it.
  - **Interface 10** doesn't change: the binary is a second producer of its text form.
- **Why:**
  - **The same text:** a Rust binary shows its prints and how it ended (D56). Printing the interpreter's text makes WP7's differential test a comparison of strings, down to the node and the detail. WP11's differential and performance rewards run the same binary (D21).
  - **Batch mode:** the self-check's runs, thousands of them, each take a process otherwise.
  - **The stack:** a main thread's 8 MiB overflowed at depth 999 through a frame of 450 vectors, a run the interpreter finishes. A frame's size depends on the def, so no stack fits every def at every depth. 1 GiB allows frames about a hundred times that one.
  - **Refusing at build time:** a binary can't call a function that doesn't exist. A stub that refused at run time would let a module build that can't run its own calls.
- **Touches:** D21; D29; D48; D56; D57; D59; D80; WP7; WP11; interface 10.

## D97 · What WP7's differential tests compare, and the pinned toolchain · Accepted (extended by D111)
- **Date:** 2026-10-28
- **Decision:**
  - **What's compared:** for every run, the interpreter's text, with checking off, and the binary's must be equal line for line: each `print`, then the outcome with its reason, node and detail. A run the interpreter can't finish in 20,000 steps is skipped, since a binary has no `limit` to show (D59).
  - **Programs and inputs,** in `b17c/test_rust.py`:
    - the 29 suite programs that pass tier 0, with 150 sampled inputs per def;
    - a module of corner cases, each with the text both must print: every runtime goal's failure, evaluation order, prints across calls, names Rust reserves, open element types, unreachable code and refused arguments;
    - 120 generated defs, from random programs that pass tier 0 by construction and use every runtime statement and expression, with 25 inputs per def.

    Inputs are small integers, `i64`'s edges and random `i64`s, and vectors of up to 8 elements, often sorted. They needn't satisfy `requires`: outside it, with checking off, runs reach the `err` paths.
  - **Builds:** every crate is compiled with warnings denied (D95).
  - **The toolchain:** rustc 1.99.1, edition 2021, with `-O` and `-C overflow-checks=on`, so that unchecked arithmetic in the runtime itself would panic rather than wrap. A build compiles and links under fixed names in a temporary directory, so the same source and toolchain give the same binary. CI installs 1.99.1.
  - **The report:** `rust.py -o BINARY --report JSON` adds a `backend` object to the module's trusted base report (D25). It records rustc's version line, commit and LLVM version, the target triple, the flags, and the SHA-256 of the emitted source and of the binary. It refuses a report written for a different input, before building. `verify.py --report` writes a whole report, so it runs first.
- **Why:**
  - **Whole texts:** comparing only whether a run failed would miss a lowering that fails at the wrong node, or with the wrong value.
  - **Skipping `limit`:** with checking off nothing bounds a loop, and the interpreter's fuel has no counterpart in Rust.
  - **Generated programs** reach combinations the suite and the corner cases don't.
  - **Pinning:** D23 pins the solver for the same reason. A newer rustc can add lints or change code generation, and the report must name the toolchain a binary came from (D25).
- **Touches:** D18; D23; D25; D59; WP7; `.github/workflows/check.yml`.

## D98 · M3's B17-0 track in the harness · Accepted (extended by D112; its feedback cut amended by D119)
- **Date:** 2026-10-28
- **Decision:** `gym/harness.py` gains a B17-0 track. It runs the same CLIs, isolation, samples and round limit as the Dafny track (WP17), so only the language differs.
  - **Tasks:** the 20 seed tasks, from `suite/accept/`. Each poses:
    - the module's header;
    - its one spec;
    - the ghost-fns that spec refers to, transitively.

    Its def, and any lemma or ghost-fn only a proof uses, are left out. `isqrt`'s lemma is the one such item today. The Dafny seed tasks already take the same preconditions (D42).
  - **The prompt:** `docs/manual.md` in full, then the task, then the rules:
    - write the def for the spec, with any lemmas, ghost-fns, and spec-and-def pairs for helpers;
    - don't restate the task's items;
    - reply in one ```lisp block.
  - **Verified:** the task's items and the agent's, in one module, pass tier 0, and every goal is proved under the canonical seed and 10 shuffled seeds (D23).
    - Redeclaring a task item is `E-TYPE-002`, so the frozen spec can't be weakened.
    - B17-0 has no `assume` or `admit`, so nothing needs banning.
  - **Feedback:** between rounds, the agent gets `agent.py check`'s JSON (D93), truncated as Dafny's output is.
  - **Recorded:** as for Dafny: the verdict, rounds, tokens and time per attempt, in the same `attempts.jsonl`, with the language as a field.
  - **Running it** spends the agents' subscriptions, so the owner starts each run.
- **Why:**
  - **The comparison M3 needs:** the same tasks, CLIs, round limit and recording as the Dafny baselines (D28, D32). A difference in pass rate, rounds or tokens is then the language's.
  - **The manual in context:** it tests D8, that agents learn a new language from its manual in context.
  - **Structured feedback:** it's part of what Babel-17 offers agents. Dafny's track gives Dafny's raw output, which is what Dafny offers.
  - **The seed tasks first:** the suite already ports them, and they verify. The AlgoVeri ports wait for B17-1 (D65).
- **Touches:** D8; D13; D23; D28; D32; D42; D65; D93; WP10; WP17; M3; `gym/harness.py`.

## D99 · Universal introduction: a lemma applied at every value · Accepted
- **Date:** 2026-10-28
- **Decision:** B17-1 gains a ghost statement, `(forall ((x T) ...) (call L e*))`. It applies the lemma L at every value of its binders. Afterwards the verifier assumes ∀x. ⟦L's requires⟧ ⇒ ⟦L's ensures⟧, with the arguments e substituted.
  - **Binders:** each has an exact type (D90) and is scoped to the call. Names follow §2's binder rules.
  - **Goals:** only the arguments' own. Each argument is checked in ghost context with the binders in scope, and its goals, such as an `idx`'s bounds, become ⟦∀x. goal⟧. L's `requires` becomes the antecedent instead of a goal, so a proof passes the binders themselves and lets L's `requires` guard them: `(forall ((i int)) (call l s i))`, not `(call l (idx s i))`.
  - **The fact:** L's `requires` and `ensures` clauses are each conjoined, and the arguments substituted without capture. Like a lemma call's `ensures`, the fact holds from the statement on, along that path.
  - **Where it may appear:** wherever a lemma call may, in def and lemma bodies. Like a lemma call, it's ghost, has no effects and moves nothing.
  - **Recursion:** a use inside L's own body carries the measure goal for every binder value, ⟦∀x. requires ⇒ 0 ≤ callee measure < caller measure⟧, under the path's assumptions, so induction stays sound.
  - **Syntax and hashing:** `forall` is already reserved, so no word is added. The binders are numbered with D45's other binders, in the same walk (D92).
- **Why:**
  - **A missing kind of proof.** A lemma proves a fact about its parameters. A ∀ in an `ensures`, invariant or `assert` is proved by the solver alone, since nothing applies a lemma at a value a quantifier binds. A ghost `while` reaches only a bounded range of integers.
  - **The evidence:** writing B17-1's accept suite found it. All 24 verified Dafny solutions of `bfs`, `coin_change`, `kruskal`, `lca` and `trie_insert` in the AlgoVeri runs use Dafny's `forall` statement, 3 to 53 times each, from all four agents. In four of the five tasks some range over an unbounded type: every path, every valid change, every common ancestor and every key. `kruskal`'s range over vertex indices and weights, which a ghost `while` could reach at much greater length.
  - **The smallest form that covers it:** one lemma call, rather than Dafny's statement with its own `ensures` and body. A body can always become a lemma, and a lemma already scopes its goals.
  - **Sound by construction:** L is proved once, for every argument that meets its `requires`, and exact binders range only over real values of their types (D90).
- **Alternatives:**
  - **Dafny's form, with a body:** more to specify, and its goals need a scope of their own, which is what a lemma already is.
  - **Nothing:** agents would have to phrase each such proof so that the solver instantiates a quantified `ensures` unaided. In the Dafny proofs above, no agent managed without the statement.
  - **An "arbitrary x" block,** as in Lean's `intro`: the same power, with a new kind of scope.
- **Touches:** D80; D90; D91; D92; B17-1 §2, §7 and §9; WP3; WP5; WP8; WP10.

## D100 · Existential elimination: naming a witness · Accepted
- **Date:** 2026-10-28
- **Decision:** B17-1 gains a ghost statement, `(obtain ((x T) ...) e)`. Its goal is ⟦∃x. e⟧. It then binds each x as an immutable ghost local, with e assumed.
  - **Binders:** each has an exact type (D90). They are locals: unique within the item (D41), and visible to the end of the enclosing block, loop body or branch.
  - **Goals:** e's own goals, under the binders, then ∃x. e, in the `E-PROOF-ASSERT` family.
  - **Where it may appear:** in def and lemma bodies, wherever a ghost statement may. A ghost local never flows into a runtime value (`E-GHOST-001`), so a witness can't change what the program computes.
  - **The word:** `obtain` joins the reserved words (D51). The binders are numbered with D45's other binders (D92).
- **Why:**
  - **A missing kind of proof.** The solver can use an ∃ that a `requires` or a callee's `ensures` gives, but a proof can't name its witness, to assert something about it or pass it to a lemma. A lemma can't return values (`E-GHOST-003`), so it can't hand one back either.
  - **The evidence:**
    - **How often:** Dafny's `:|` names a witness in 102 of the 327 verified AlgoVeri solutions in the runs, across 32 of the 64 tasks.
    - **In B17-1's suite:** every verified solution of `segmenttree_query`, `bfs` and `kruskal` uses it.
    - **What `segmenttree_query` needs it for:** the parent's witness is a child's, and the proof has to name it to relate the two views. Codex's review of the suite found that step missing.
  - **Today's workaround:** compute the witness at runtime and return it. That costs a result, and works only when the witness is computable.
- **Alternatives:**
  - **A `choose` expression,** Hilbert's ε: its goal would arise wherever it appears, and two uses with the same body would have to denote the same value. A statement scopes the witness to one place.
  - **Lemmas with results:** every call would bind them, and lemmas would stop being pure facts.
- **Touches:** D41; D51; D90; D92; D99; B17-1 §2, §7 and §9; WP3; WP5; WP8; WP10.

## D101 · How the toolchain picks a subset · Accepted
- **Date:** 2026-10-28
- **Decision:** each `b17c` entry point takes the subset it reads, 0 or 1: `subset=` in Python, and `--subset N` on the command line.
  - **Subset 0** is B17-0 exactly as frozen: its reserved words, grammar, types and labels. **Subset 1** is B17-1's.
  - **The default** is 0 until B17-1 freezes. It then becomes 1, the newest frozen subset, and so on for later subsets. Whatever relies on B17-0 then names subset 0: M3's B17-0 track, the manual's checks and B17-0's tests.
  - **Later,** the manifest (interface 4) declares a module's subset, and the tools read it from there.
  - **In order:** the parser takes it first. The hasher, checker, interpreter, verifier, backend and agent protocol take it as each extends to B17-1.
- **Why:**
  - **B17-1 isn't a superset of B17-0 as written.**
    - **Reserved words:** B17-1 reserves 20 words that a B17-0 program may use as names, such as `map` and `field`.
    - **Types:** it accepts types that B17-0 rejects. One is `(seq (seq int))`, for which B17-0's frozen tests and the manual expect `E-TYPE-001`.
  - **B17-0's outcomes must not change:** B17-0 is frozen (D44), and M3's B17-0 track measures agents writing B17-0.
  - **A draft's rules shouldn't change what the tools do by default.**
- **Alternatives:**
  - **Always the newest subset:** that breaks B17-0's frozen tests and the manual, and changes M3's track mid-experiment.
  - **The subset in the module text:** that changes B17-0's frozen grammar and every hash.
  - **A toolchain per subset:** that duplicates every tool.
- **Touches:** D44; D65; D98; interface 4; WP2; WP3; WP5; WP7; WP8; WP15; M3.

## D102 · Membership in a finite collection bounds a quantifier's binder · Accepted (refines D58; refined by D126)
- **Date:** 2026-10-29
- **Decision:** D58 gains one kind of conjunct that can't fail and gives bounds, in both subsets.
  - **The conjunct:** `(contains E x)`, where x is an unassigned binder, E mentions no unassigned binder, and E is defined here, with a finite set, a sequence or a map as its value.
  - **The bound:** x takes only E's members, or a map's keys, intersected across such conjuncts. For an `int` binder, the comparisons' bounds apply too. The binder may have any type but `bool`, which ranges over both its values already (D58), so this is how a quantifier over a type B17-1 adds is evaluated.
  - **What doesn't bound:** a set built by `iset-of` is kept as its predicate (`docs/b17-1.md` §8), and evaluating its membership might fail, so a conjunct testing membership in one ends the list, as any conjunct that might fail does.
  - **No members:** an empty E makes the guard hold nowhere, whichever binder it names, as an empty range from comparisons does (D58).
  - **Evaluation:** members are taken in a fixed order, the value order the interpreter prints sets in, so a run stops at the same point everywhere.
- **Why:**
  - **The suite:** B17-1's specs say what a tree or trie holds as a set, and quantify over its members: `bst_insert`'s `is_bst` reads `(forall ((x int)) (=> (contains (view l) x) (< x v)))`. D58 reads no range off that guard, so `is_bst` was unknown on every tree but a leaf.
    - Every `insert` and `search` precondition went unchecked.
    - An input that isn't a search tree then ran, and its failure was charged to the `def`'s `ensures` instead of the input.
    - With D102, every clause of `bst_insert` and `bst_search` is evaluated on the suite's inputs, and so is `trie_insert`'s range for its key's bytes.
  - **Sound by D58's argument:** the conjunct can't fail once E is defined and finite, and a point outside E makes it false. So skipping the point changes nothing and hides nothing.
  - **L1 needs it:** D80 counts a goal as tested only when checking evaluates it, so without D102 no property test could cover a set-based spec.
- **Alternatives:**
  - **B17-1 only:** B17-0's spec text says nothing about checking, which D57 and D58 define for the tools. No B17-0 suite program has such a guard, so its outcomes are unchanged, and an agent writing B17-0 gets the same precision.
  - **Enumerating whole types:** booleans and tuples of them are finite, but data and sequence types aren't, and a bound read off the guard covers what the suite needs.
- **Touches:** D57; D58; D80; WP15; `docs/b17-1.md` §8.

## D103 · How the verifier encodes B17-1, refining D89 · Accepted (refines D61 and D89; refined by D105, D106 and D108)
- **Date:** 2026-10-29
- **Decision:** WP5 implements interface 11 v0.2 as D89 says, with four changes.
  - **A datatype per instance:** each instance of a data type, such as `(option int)` or `(option node)`, is a monomorphic SMT datatype, not one parametric datatype per data item. Instances are keyed by their sorts, so `i64` is `int` and vectors and slices are sequences. An instance is declared together with the instances it refers to and that refer back to it, as `node` and `(option node)` do. Tuples stay one parametric datatype per arity.
  - **Set operations are lambdas:** `union`, `inter` and `diff` of sets are lambdas over their arrays, not array maps. Maps' `union` is a lambda too.
  - **`match` binders are selectors:** in each arm the scrutinee passes its constructor's test, and the binders are its selectors. By the datatype axioms, the scrutinee then equals its constructor applied to them, which is what D89 asks for. Selectors also work in ghost-fn definitions, which are expressions, with no place for fresh constants.
  - **Equality of values holding sequences:** a tuple or data value that holds a sequence is compared by SMT equality, not by a predicate per sort. A sequence itself is still compared by length and elements, and so are the sequences inside it.
- **Three rules D89 left unsaid,** the first two in both subsets:
  - **Recursive ghost-fns:** a recursive ghost-fn's defining equation holds only for arguments of its parameter types that satisfy its `requires`. That is exactly where its measure was proved. An SMT integer or field outside `i64` isn't a value of its type, and the recursion needn't descend there.
  - **`seq-build` under binders:** a `seq-build` under a quantifier's or statement's binders, or in a ghost-fn's body, is a function of those variables, not one constant. Its length and elements are facts at every point where its length is at least 0.
  - **A validity predicate per data type:** it says a value's `i64`s and vector lengths fit, through tuples and sequences too. Parameters, call results and `match` binders assume it, as B17-0's `i64` values assume they fit.
- **Unchanged from D89:**
  - sequences per element sort, with §9's facts;
  - multisets as count arrays, sets as arrays to `Bool`, and maps as arrays to `option`;
  - `rank` as a function per data sort with its axioms;
  - `FIELD` guarding every selector.
- **Names:** B17-1's sorts, constructors, selectors and functions get generated names, such as `d!3`, `c!4`, `f!5`, `s!6`, `len!6` and `rank!7`. Interface 11's canonical form renames them, so renaming a data type, constructor or field changes no query and keeps every proof in the cache (D63). A query declares only the sorts, datatypes, sequence facts and `rank` axioms its names use, so an edit elsewhere in the module leaves it unchanged.
- **Why:**
  - **Per instance:** a type parameter under a sequence, as in `(data stack (a) (stack (items (vec a))))`, would need sequence functions over a parametric sort. SMT-LIB 2.6 can't declare those, so D89's parametric datatypes can't hold such a field. With one datatype per instance, every field has a concrete sort.
  - **Lambdas:** `bst_insert`'s `is_bst` postcondition proved under 6 of 11 seeds with array maps, and under all 11 with lambdas, using about 2% of the resource units. Z3 reduces a lambda at each `select`.
  - **The first two rules are soundness fixes.** Without them, the verifier proved `false` in B17-0 as well as B17-1. A ghost-fn `bad` on an `i64` with `(if (> x 9223372036854775807) (not (bad x)) true)` proved `bad(x) = not bad(x)`. An `exists` over a quantified `seq-build` length proved, because the sequence was one constant whatever the binder. No B17-0 suite query changes.
  - **SMT equality:** it is sound. Program values that are equal are the same SMT value in the intended model, so assuming SMT equality assumes nothing false. It is incomplete: it can't prove two values equal when their sequences are different terms with the same elements. No suite program compares such values, and the predicate D89 describes can be added when a proof needs it.
- **Touches:** D61; D63; D89; D92; WP5; interface 11; `docs/b17-1.md` §9.

## D104 · A data type's recursion is regular · Accepted (refines D83)
- **Date:** 2026-10-29
- **Decision:** a data type uses itself only as itself applied to its own parameters, in their order. Any other use is `E-TYPE-001`. So `(data nest (a) (stop) (more (next (nest (option a)))))` is rejected, and `(data tree (a) (leaf) (node (val a) (kids (vec (tree a)))))` is not. This adds to D83's well-formed types (`docs/b17-1.md` §3).
- **Why:**
  - **Infinitely many instances:** a `nest i64` holds a `nest (option i64)`, which holds a `nest (option (option i64))`, and so on.
  - **The verifier:** D103's datatype per instance never finishes declaring them, and SMT-LIB's parametric datatypes reject such a type too. Codex found the verifier recursing without end on one.
  - **The backend:** Rust compiles generics one instance at a time, so the emitted crate would meet the same infinite expansion.
  - **Little use in B17-1:** functions take no type parameters, so a function over `nest i64` couldn't recurse into its field anyway.
  - **Distinct types already can't cycle:** E-TERM-002 rules out two data items containing each other. With D104, a module's instances are finite.
- **Alternatives:** a verifier error for such a module. That would be a type the checker accepts but no other tool can handle.
- **Touches:** D83; D103; WP3; WP5; WP7; `docs/b17-1.md` §3 and §13; `suite/b17-1/`.

## D110 · How B17-1 lowers to safe Rust · Accepted (extends D95; refined by D109)
- **Date:** 2026-10-29
- **Decision:** with subset 1 (D101), `b17c/rust.py` turns each B17-1 module that passes tier 0 into one crate, as D95 does for B17-0. Without a subset, its output is the same, byte for byte, as before B17-1.
  - **Data types:** each data type the program uses becomes an enum in a module of its own, `data`, with a variant per constructor and its fields in order. Names Rust reserves become raw identifiers, as D95 says for values.
  - **Type parameters:** a parameter is a Rust type parameter only when a value can hold a value of its type, through fields, vectors, tuples and other data types. Tier 0 already computes that set for D90. The others are dropped, so `(ph int)` is the Rust type `ph`. Since D104 makes recursion regular, a module uses finitely many instances, and each is a Rust type.
  - **Boxed fields:** a field whose type mentions its own data type other than inside a vector is a `Box` (D86). A `match` arm's binder for one takes the value out of its box, since the binder owns it (§5 rule 4).
  - **Copying:** a data type that moves only through its arguments, or never, derives `Clone` and `Copy`. Rust bounds each parameter by `Copy`, so `(option i64)` is copied and `(option tree)` moves, as §5 rule 1 says. A type that moves whatever its arguments, being recursive or holding a vector, derives neither. Tuples are Rust tuples, of any arity.
  - **Reading:** `field` calls a method of the data type that matches the value's constructor, and stops the run with `err FIELD` and the interpreter's detail where the constructor lacks the field. `idx`, `field` and `get` read a moving value through a reference, so it never leaves its place (§5 rule 3), and copy a copied one. `is` is `matches!`.
  - **Constructors** name their type arguments, as tier 0 inferred them, so `(none)` with no destination is `option::<i64>::none` (§4). Every integer literal is typed `i64`, since a tuple or a type argument may give it no type of its own.
  - **Updating through a place:** `set-idx`, `push` and `replace` first evaluate the place's indices in source order, then the statement's index and value, into temporaries. They then walk the place from its root as a chain of `&mut` references, checking each `idx` and `field` on the way down, as the interpreter does, and change the part where it is. `replace` is `std::mem::replace`. A place that is a variable keeps D95's form.
  - **`match`** becomes Rust's `match`, as a statement or an expression.
  - **The binary's values:** an argument is read as a term of interface 10's text form, so `(some 3)`, `(tuple 1 false)` and nested values are values. Results print as the interpreter prints them. Each data type, each tuple arity the crate uses, and `Box` read and print their own values.
  - **Lints:** B17-1's types and constructors are lowercase, so `non_camel_case_types` joins D95's list.
- **Why:**
  - **Enums:** D79 says data types become Rust enums. A module of their own keeps type names apart from value names, as D82 does, and from the names Rust and the runtime use, such as `str`, `std` and `rt`, which B17-1 allows as type names.
  - **Only the parameters a value holds:** Rust rejects a parameter that no field uses (E0392). Dropping it needs no marker field, which every `match` would then have to skip.
  - **Copying by derive:** a derive's `Copy` bound on each parameter is §5 rule 1 applied to each instance.
  - **Places through references:** they update in place, as §8 says Rust does. The temporaries keep the interpreter's order, so an index's or a value's own `err` comes before any check on the place's way down.
  - **One method per field:** the data type is the one place that knows which constructors have a field, and it gives the interpreter's message.
  - **Literals:** without a type, `(tuple 1 9223372036854775807)` would be a tuple of `i32`, which rustc rejects.
- **Touches:** D18; D79; D82; D83; D84; D86; D90; D95; D96; D101; D104; WP7; `docs/b17-1.md` §3, §5, §6, §8.

## D111 · What WP7's differential tests compare for B17-1 · Accepted (extends D97)
- **Date:** 2026-10-29
- **Decision:** `b17c/test_rust.py` checks B17-1 under subset 1 as D97 checks B17-0, comparing the interpreter's text with checking off and the binary's, line for line. B17-0's part is unchanged.
  - **The suite:** the 15 programs of `suite/b17-1/` that pass tier 0, which are the 10 accept programs and the 5 proof rejects.
    - **Their own inputs:** each accept program runs on `test_interp.py`'s inputs, its spec's examples and the inputs outside its `requires`.
    - **The proof rejects:** two have defs that show their fault, and run into it: `err BOUNDS` from `replace` and `err FIELD`.
    - **Random inputs:** 40 per def.
  - **Corners:** a module of cases, each with the text both must print:
    - names Rust reserves or uses, as types, constructors and fields;
    - parameters no value holds, and recursion through `option`, which is boxed;
    - `FIELD` and `BOUNDS` in expressions and through places, and the order of a place update's evaluation and checks;
    - `replace`, `match`, tuples, open type arguments, and arguments that must be refused;
    - a list a million long, which only the binary runs, since the interpreter's steps can't reach it.
  - **Generated programs:** 96 defs, from random B17-1 programs that pass tier 0 by construction, with 25 inputs per def. Their data types are copied, recursive and boxed, holding vectors, and generic, and their bodies use places, `replace`, `match`, constructors, tuples, `seq-build` of data and calls.
  - **Inputs** are drawn for each type, with data values a few levels deep.
  - **Refusals:** `emit()` refuses every tier 0 reject of `suite/b17-1/`, D104's recursion at a growing instance among them.
  - **The command line:** `rust.py --subset 1 --run` prints what `interp.py --subset 1` prints, with the same exit code.
- **Why:** the same as D97's. Places and data values add failures at new nodes, `FIELD` among them, and a new order of evaluation, which only whole texts compare.
- **Touches:** D97; D101; D104; D110; WP7; `.github/workflows/check.yml`.

## D105 · Literals of sequences compare by elements, and other refinements of D103 · Accepted (refines D61 and D103)
- **Date:** 2026-10-29
- **Decision:** three refinements of D103's encoding, each found while finishing the suite's proofs.
  - **Literals of sequences:** a set literal whose elements are sequences is a lambda. Its members are the sequences equal to one of its elements, compared by length and elements as `==` compares sequences. A map literal or `update` with sequence keys matches a key the same way. Literals of other element types keep D103's stores.
  - **A constant `seq-build`:** when a `seq-build`'s body doesn't use its index, every element is the body. So its multiset is the body counted `n` times, and the verifier says so.
  - **Validity covers `i64`s only:** D103's validity predicate says a data value's `i64`s fit, through tuples and sequences, and no longer says its vectors' lengths fit. A data type with no `i64` inside, such as a trie's `node`, has none, and its recursive ghost-fns' equations aren't guarded by one. A vector parameter still has its own length fact, as in B17-0.
- **Why:**
  - **Literals:** a store keyed by an SMT sequence term holds that term, but sequences are equal by their elements. So `(iset-lit (drop key 0))` and `(iset-lit key)` couldn't be proved equal, and `trie_insert`'s view of its keys couldn't be proved at all. With members compared by elements, both prove.
  - **Constant `seq-build`:** `bfs` counts the `-1`s in a vector built by `(seq-build n (fn (j) -1))`. §9's multiset facts cover only empty, one-element and concatenated sequences, so the count had no value. With this fact, its invariant holds on entry.
  - **Validity:** guarding a recursive ghost-fn's equation by a vector-length fact made `trie_insert`'s `well_formed` unprovable on a newly built node, since showing a node valid meant proving a quantified fact about its vector. The guard has to match only the facts the ghost-fn's termination proof used. Those now leave out lengths inside data values, so soundness is unchanged.
- **B17-0:** the constant `seq-build`'s count is a fact about sequences, so it holds in B17-0 too, refining D61. The other two refinements are B17-1's alone, since B17-0 has no sets, maps or data values. All 511 of B17-0's suite queries are byte-identical, since its one `seq-build` uses its index.
- **Touches:** D61; D89; D103; WP5; `docs/b17-1.md` §9; `suite/b17-1/accept/`.

## D106 · B17-1's ghost-fns unfold where they're applied · Accepted (refines D61 and D103)
- **Date:** 2026-10-29
- **Decision:** in B17-1's queries, a non-recursive ghost-fn with parameters is a declared function, with its definition as an axiom triggered by its applications, as a recursive one's already is (D61). It used to be a `define-fun`, which Z3 expands as a macro wherever it appears.
  - **No guard:** the axiom isn't guarded by the `requires`, since a function that doesn't call itself is total.
  - **A ghost-fn with no parameters** stays a `define-fun`.
  - **B17-0's queries keep their macros,** so all 511 of its suite's queries stay byte-identical.
- **Why:** `bfs`'s correctness proof.
  - **With macros:** `is_path` and `has_edge` were inlined into every invariant that mentions them, an existential inside a universal, quantifiers within quantifiers. Each of the inner loop's queries carried some twenty such invariants, and at 15 times the budget Z3 made 5–8 million quantifier instantiations and still returned unknown.
  - **Folded:** the same proof went from 446 to 455 of its 457 goals. With its invariants restated as folded predicates, and each update's effect on them proved by a small lemma, all 405 goals of the final proof prove under 10 shuffled seeds. So do `coin_change`'s 236, built the same way.
- **Effect on the other programs:**
  - **`longest_palindrome_substring`:** its brittle invariant now proves under every seed.
  - **`lca`:** one goal turned brittle, and one `assert` fixed it.
  - **Proof style:** a proof can now use an invariant as one atom, such as `(sorted_q dist queue)`, which matches another copy of itself by congruence instead of by instantiating a quantifier.
- **Sound:** the axiom says the function equals its body at every argument. The body defines exactly that function, so the axiom assumes nothing a macro didn't. Only when Z3 expands it changes.
- **Alternatives:**
  - **Only restructuring the proofs:** with macros, even a lemma's small query carried every invariant's unfolded quantifiers.
  - **Folding in B17-0 too:** that would change frozen queries whose proofs were written against macros.
  - **An opacity annotation** with an explicit reveal, as in Dafny: folding by default needed none so far.
- **Touches:** D61; D63; D91; D103; WP5; `docs/b17-1.md` §9; `suite/b17-1/accept/`.

## D107 · Ghost multisets, sets and maps are covariant · Accepted (supersedes D70's and D83's subtyping clauses; refines D85)
- **Date:** 2026-10-29
- **Decision:**
  - **In both subsets:** in ghost code, `(multiset T) <: (multiset U)` when T <: U, as sequences already are.
  - **In B17-1:** also `(iset T) <: (iset U)` when T <: U, and `(map K V) <: (map K' V')` when K <: K' and V <: V'.
  - **Data types:** every parameter is then covariant, so D83's variances no longer decide subtyping.
    - **The fixed point stays,** for D83's other use of it: a data type may not reach itself inside an `iset`, `map` or `multiset`, even through another type's parameter.
    - **An example:** `(data box (t) (mkbox (s (iset t))))` with `(data bad () (base) (mkbad (x (box bad))))` stays `E-TYPE-001`, since Z3 can't declare it.
  - **Joins:** two collections of the same kind join at their elements' join. So `(== (multiset a) (multiset (seq_update a i e)))`, with `a` a vector of `i64`, compares two `(multiset int)`s.
  - **Two-collection operations:** `msum`, `union`, `diff` and `inter` take two collections whose types join, and give the join. Today `docs/b17-1.md` §7 asks for one type.
  - **Unchanged:**
    - narrowing: `(seq int)` still isn't a `(seq i64)`;
    - the rest of D70: ghost arithmetic is `int`, and `occurrences` takes a sequence;
    - runtime code, which has no subtyping (D34), and no multisets, sets or maps;
    - D85's literals, which still take their element types from their destination. That rule also types empty literals, but its stated reason, that sets have no subtyping, goes.
- **Why:** M3's first run (ACTIVITY, 2026-10-29).
  - **The trap:** every core ghost-fn, such as `seq_update`, is stated over `int`. So `(multiset (seq_update b i e))` is a `(multiset int)` while `(multiset b)` is a `(multiset i64)`, and D70 says they don't compare.
  - **No way out:** declaring the update `(seq i64)` instead is narrowing, and fails the other way. In `partition`'s third sample, Codex switched between the two errors from round 3 to round 8.
  - **What it cost:** 26 of Codex's 104 calls were rejected for D70, and two of its five failures ended on it. Dafny has no split between a bounded integer and a mathematical one, so it has no such case.
- **Sound:**
  - **Same values:** ghost values are immutable, and every `i64` is an `int`. So a multiset, set or map of `i64` values is the same mathematical value as one of `int`. Equality is extensional on both, so it compares the same either way.
  - **Mutation is where covariance fails,** since a writer could put an `int` through the wider view. Ghost collections are never written in place.
  - **D83's reason answered:** it kept parameters inside sets and maps invariant "or a wrapper around `(map i64 bool)` would pass for one around `(map int bool)`." As ghost values the two are the same map, so it may.
- **Free outside the checker:**
  - **The encoding:** `i64` and `int` share SMT's `Int`. So both multisets are `(Array Int Int)` and both sets `(Array Int Bool)`, and data-type instances are already keyed on that sort (`norm` in `goals.py`). An accepted program's types don't change, so its queries shouldn't. The implementation must show that B17-0's 511 suite and core queries stay byte-identical. A trial implementation, in memory, during Codex's review changed no type or query in either subset's suite.
  - **The interpreter and Rust:** the interpreter holds Python integers either way, and the Rust backend erases ghost types.
- **The checker's change:** `check.py`'s `join` and `sub`, and B17-1's `join1` and `sub1`, gain the three collections, and the four operations join their operands. The variance pass stays, but now only checks well-formedness.
- **B17-0 is frozen; this changes it.**
  - **Only loosens it:** it accepts programs B17-0 rejected, and every program it accepted keeps its types, meaning, hashes and queries. No B17-0 suite label changes.
  - **Version 1.1:** `docs/b17-0.md`'s status line will say so, and so will the README and roadmap where they cite 1.0.
  - **Why amend it at all:** B17-0 is the subset M3 runs, so a rerun of the hard tasks measures the change.
- **Labels:** B17-1's reject `E-TYPE-001-iset-without-subtyping` widens an `(iset i64)` to an `(iset int)`, which becomes valid. It will become `E-TYPE-001-iset-narrowing`, which narrows instead, so the suite still pins the rule's edge. Three `test_check.py` rejects become accepts: D70's multiset comparison, an `msum` of the two multisets, and the invariant `bag`.
- **Alternatives:**
  - **Multisets only:** fixes what M3 saw. But it leaves sets and maps with the same trap for B17-1's ports, and keeps D83's variances.
  - **B17-1 only, with B17-0 left as frozen:** the M3 track keeps the trap until its tasks move to B17-1, which needs a manual for B17-1 first.
  - **An explicit `widen`:** a cast agents would have to know about. M3 showed they don't find what the manual doesn't state.
  - **Core ghost-fns at `i64` too:** a second copy of the library, per element type.
  - **A hint in `E-TYPE-001` only,** as the roadmap offered: it names a workaround, but the workaround is still needed.
- **Touches:** D34; D70; D83; D85; WP3 (`b17c/check.py`); WP8 (`docs/manual.md` §3); `docs/b17-0.md`'s status and §3; `docs/b17-1.md` §3, §4, §7 and §14's summary of D83; `suite/b17-1/reject/`; `b17c/test_check.py`; the README and roadmap's version references.

## D108 · Equal sequences are the same sequence · Accepted (refines D61, D89 and D103)
- **Date:** 2026-10-29
- **Decision:** in both subsets, `==` on sequences is a predicate per sequence sort, `eq`, with two axioms.
  - **By elements:** two sequences with equal lengths and equal elements are `eq`. Nested sequences compare their elements by their own sort's `eq`.
  - **Identity:** `eq` sequences are equal in SMT. So `multiset`, `take`, ghost-fns and every other function agree on them once they're compared, and so does SMT equality of a tuple or data value that holds them.
  - **The limit, in B17-1:** identity comes from an `eq` the query states. A comparison the program doesn't write is still SMT identity: a sequence looked up in a set, a map, a multiset's counts or a sequence of sequences. So it may need an `assert` comparing the two sequences first. `(contains (seq-lit (drop s 0)) s)` proves after `(assert (== (drop s 0) s))`, and fails without it, as both did before D108. B17-0 can't meet this, since its collections hold only `bool` and integers.
  - **Only where used:** a query gets a sort's axioms only when it compares sequences of that sort, as D61's division axioms are included only where they're used. Every other query is unchanged, byte for byte.
  - **D89's predicate:** this is D89's "per-sort equality predicate that implies SMT equality". D103 kept the comparison of lengths and elements but never added the implication, and B17-0 never had it.
- **Why:** M3's first run (ACTIVITY, 2026-10-29).
  - **The gap:** `==` on sequences was a formula over lengths and elements, never SMT equality. So nothing else learned from it. A body-less lemma with `(requires (== x y))` and `(ensures (== (multiset x) (multiset y)))` failed at both `i64` and `int`.
  - **What it cost:** Claude's two attempts that took more than one round stalled there. Its slow `insertion_sort` proved the fact by induction in round 5, and its failed `partition` spent all 8 rounds on it. The suite worked around it too: `kruskal`'s `tw_eq` and `coin_change`'s `ext_totals` are induction lemmas for a function's value on equal sequences.
  - **Replayed with D107** on the run's 175 recorded rounds: 17 that failed a proof now verify, and D107 alone verified none.
    - **Claude:** both attempts that took more than one round now verify in round 1, which doesn't depend on feedback. Those are the slow `insertion_sort` and the failed `partition`.
    - **Codex:** two failed `insertion_sort` attempts verify from their recorded round 6. Their earlier rounds' feedback would have differed, so this shows only that those proofs were right. No `partition` attempt verifies.
  - **With D108:** that lemma proves in both subsets. A tuple holding a sequence proves equal to another once an `assert` compares their sequences. Before, it couldn't be proved at all, as `docs/b17-1.md` §9 says.
- **Sound:** §9 defines sequence equality by lengths and elements, and every function of a sequence depends only on its value. A model: finite sequences, with `nth` outside the range a fixed default. Every other axiom holds there.
- **Measured** under 10 shuffled seeds:
  - **B17-0:** all 442 of the suite's queries are byte-identical. 40 of `core.b17`'s 69 change, and all 69 prove, in 9.11M units against 9.10M.
  - **B17-1:** 680 of 1,660 queries change, all in `bfs`, `coin_change` and `trie_insert`. All three still prove every goal, in 0.1% more units, 1.5% fewer and 6% fewer. The rest are byte-identical, and every proof label holds.
- **Not done: comparing by `eq` inside lookups.** Membership in a sequence of sequences could compare by `eq`. Array keys would need every set and map of sequences to be a lambda, as D105's literals are. Nothing in the suite or M3 needs either. It's left until a task does.
- **Two variants were tried and dropped:**
  - **Dafny's form, in every query:** `eq` as equivalent to equal lengths and elements, with triggers on the elements. The suites took 6% and 7% more units, and `coin_change`'s `keep_ok_wc` ran out of budget under the canonical seed. Its elements direction is redundant, since identity gives it by congruence.
  - **One implication, in every query:** two of `lca`'s goals ran out of budget under one seed in 11. `lca` has no sequences, so only the prelude's growth moved them. That's why a query gets the axioms only when it compares sequences.
- **Spec text:** `docs/b17-0.md` §9's encoding note and `docs/b17-1.md` §9's equality note say so. B17-0's language doesn't change: §9 already defined equality this way. So it stays at version 1.1.
- **Touches:** D61; D89; D103; WP5 (`b17c/goals.py`); interface 11's queries; `docs/b17-0.md` §9; `docs/b17-1.md` §9; `b17c/test_verify.py`.

## D109 · B17-1's readings from its freeze review · Accepted (refines D41, D73, D82, D92 and D110; refined by D113)
- **Date:** 2026-10-30
- **Decision:** before B17-1 freezes, `docs/b17-1.md` states seven rules its draft left unclear or stated wrong.
  - **Moving call arguments:** a call argument of a moving type is a variable, as D73 says of vectors. A constructor call, `tuple` or `(vec-new)` there is `E-OWN-006` (§5 rule 7).
  - **The core library's `option` counts for D92:** a module's data item with `option`'s spec hash, such as `(data maybe (a) (nothing) (just (v a)))`, is `E-TYPE-002` (§2).
  - **Which operand types the other:** in `union`, `diff`, `inter`, `==` and `!=`, the second operand takes the first's type as its destination when that type isn't `bool`, `i64` or `int`. When only the first is a literal, a set, map or sequence literal, `(vec-new)` or a constructor call, it takes the second's instead (§4). The draft named only a literal operand, and not `!=` or two literals. An integer comparison gives no destination, so in `(== x 9223372036854775808)` the literal is an `int`, as in B17-0.
  - **Constructors take the destination first:** a constructor call's type parameters come from its destination, as set and map literals' do, and then from its arguments (§4, §7). §7's draft said arguments first. With the destination first, `(ghost-let x (option i64) (some 1))` is accepted, its 1 an `i64`.
  - **Names (D82):**
    - data type names are unique within a module;
    - a type parameter may not reuse its item's other type names or be `option`, and it hides any other data type of the same name within its item (§2);
    - `option` is reserved as a type name, and `none` and `some` as value names (§9).
    - The draft made type parameters "unique within a module", which every data item with a parameter `t` would break, `option` included.
  - **Case binders and the names in scope (D41):** a case binder may not reuse a name in scope: an enclosing binder's, or a result's in `ensures`. That is `E-TYPE-002`, as for a binder that reuses one (§2). The draft said only that case binders follow D41, which covers parameters and locals.
  - **D110's default:** its byte-identical output is now that of `--subset 0`, since B17-1 is the default subset once it freezes (D101).
- **What changes:**
  - **Five readings change no outcome,** since they are what `b17c` already did.
  - **Two needed checker fixes, which made the code follow the text:** a type parameter named `option`, which the draft already forbade, and a case binder reusing an enclosing binder's or result's name.
  - **The case-binder fix was a bug fix.** Tier 0 kept the outer binding while the interpreter, verifier and Rust backend bound the field, so a def returning a `(vec i64)` ran to a vector of booleans.
- **Why:** a fresh review of the text against `b17c`, finishing the one Codex began before its quota ran out, found each of these, and a second review checked the fixes (ACTIVITY, 2026-10-30). After the freeze, each would take a decision. Settling them now keeps the text and the tools in agreement at version 1.0.
- **Alternatives:**
  - **Change the tools instead.** Allowing a constructor as a moving call argument, or making operands symmetric, accepts more programs. That's a loosening, which can follow the freeze cheaply, as D107 did for B17-0. So the stricter readings freeze now.
  - **Leave the text as drafted.** Then the frozen text and the tools would disagree from the start, and every port would meet the difference.
- **Touches:**
  - D41; D73; D82; D92; D101; D110;
  - `docs/b17-1.md` §2, §4, §5, §7 and §9;
  - WP3: `b17c/check.py`'s `declare`, `data_item` and `E-OWN-006` messages;
  - `suite/b17-1/reject/`.

## D112 · M3's B17-1 track · Accepted (extends D98; prompt amended by D115, by D116 for one run, and by D117)
- **Date:** 2026-10-30
- **Decision:** `gym/harness.py` gains a B17-1 track, built as D98's B17-0 track is, so M3 can add B17-1's tasks now that B17-1 is frozen (D65).
  - **Tasks:** first the 10 AlgoVeri ports in `suite/b17-1/accept/`, then each port WP10 adds. Each poses:
    - the module's header;
    - its first spec, which is AlgoVeri's entry point;
    - the data items and ghost-fns that spec refers to, transitively.

    The other specs and every def are the hidden solution, and so is any lemma or ghost-fn only a proof uses. Three ports have helper specs: `lca`, `longest_palindrome_substring` and `trie_insert`. The Dafny side is the same task in `gym/tasks/algoveri/`, whose contracts the ports keep (D42).
  - **The prompt:** `docs/manual.md`, then a new B17-1 supplement, `docs/manual-1.md` (WP8), then the task and D98's rules.
    - **The supplement** teaches what `docs/b17-1.md` adds, with every example checked, as `test_manual.py` checks the manual's.
    - **The B17-0 track's prompt** doesn't change.
  - **Verified:** as in D98, at subset 1: tier 0 passes, every spec has a def, and every goal is proved under 11 seeds.
  - **Feedback:** `agent.py check`'s diagnostics at subset 1. So WP6's protocol extends to B17-1:
    - its codes and node IDs;
    - counterexamples with tuple and data values, which the interpreter replays.
    - `agent.py` takes `--subset`, with D101's default, and M3's B17-0 track names subset 0.
- **Why:**
  - **M3 needs harder tasks.** On the seed tasks, the two languages differ only in tokens (ACTIVITY, 2026-10-30).
  - **These are harder:** in Dafny, the 10 took Claude up to 5 rounds and Codex up to 6, and Codex failed `kruskal` in both AlgoVeri runs. Their B17-1 proofs are long: `kruskal` has 28 lemmas and `bfs` 19.
  - **They're ready:** they cover every B17-1 feature (`docs/b17-1.md` §13), and all verify end to end.
- **Alternatives:**
  - **One manual for both subsets.** That changes the B17-0 track's prompt, so its next run would be a new run, and every B17-0 task would pay for features it can't use.
  - **Posing every spec.** That gives away the helpers' design, which the agent should choose, as D98 leaves the B17-0 solutions' lemmas out.
  - **Waiting for more ports.** The 10 can run now, and later ports join the same track.
- **Order of work:**
  1. `agent.py` at subset 1;
  2. `docs/manual-1.md`, with its checks;
  3. the harness track and its self-check;
  4. a first run, which the owner starts, as with M3's first.

  WP10's further ports proceed alongside.
- **Touches:** D42; D65; D98; D101; WP6 (`b17c/agent.py`); WP8 (`docs/manual-1.md`, `b17c/test_manual.py`); WP10; WP17 (`gym/harness.py`, `gym/test_b17.py`).

## D113 · Corrections to B17-1's frozen text · Accepted (refines D109)
- **Date:** 2026-10-30
- **Decision:** `docs/b17-1.md` becomes version 1.1, with four statements corrected to what the tools already did. No program's outcome changes, and the suite doesn't change.
  - **A sequence literal's destination (§4):** a sequence literal takes its element type only from a `seq` destination, as in B17-0 (D70). A vector or slice gives it none. So with v a `(vec i64)`, in `(== v (seq-lit 9223372036854775808))` the literal is a `(seq int)`, and the two compare as `(seq int)`s. D109's operand rule hands the vector's type over, but the literal doesn't take it.
  - **An `iset-of` set equals itself (§8):** in the interpreter, such a set is equal to itself, as every value is (§7), and its equality with any other value is unknown. The draft said every equality with one was unknown. The interpreter has done this since its B17-1 review (ACTIVITY, 2026-10-29).
  - **Checked lemma calls (§8):** a checked run evaluates a lemma call's `requires` and `ensures` (D57). Only a `forall` statement checks nothing, since it applies the lemma at every value of its binders. The draft said a lemma call checks nothing either.
  - **`option` in the suite (§9):** five of the accept programs use `none` or `some`. The draft said no suite program did.
- **Why:** Codex's review of the frozen text, the one its quota had cut short, found these four (ACTIVITY, 2026-10-30). Each is a statement the tools contradict, and the tools follow the accepted decisions.
- **Alternatives:** for the first, let a vector or slice destination type a sequence literal's elements. That would make `(== v (seq-lit 9223372036854775808))` `E-TYPE-001`. The same program passes B17-0's frozen rules, and D101 keeps B17-0's outcomes as they are.
- **Touches:** D57; D70; D101; D109; `docs/b17-1.md` status, §4, §8, §9 and §14; the README's and roadmap's version references.

## D114 · A goal for `push`'s length · Accepted (amends D29)
- **Date:** 2026-11-02
- **Decision:** `(push v e)` has an `E-PROOF-OVERFLOW` goal, ⟦len v < 2^63 − 1⟧, in B17-0 and, through any place, in B17-1. A vector's length reaching 2^63 becomes a runtime error the verifier rules out, as an `i64` overflow is, and no longer an allocation failure.
  - **The interpreter** is `err OVERFLOW` on such a push (`b17-0.md` §8), though no run gets near it.
  - **Real allocation failure stays outside the semantics** (D29). A vector fails to allocate long before 2^63 elements, and that still aborts.
  - **The suite:**
    - `merge_sorted`, the worked example, keeps `(== (len out) (+ i j))` as an invariant;
    - `dedup_sorted` keeps `(<= (len r) i)`;
    - `prefix_sums` requires `(< (len a) 9223372036854775807)`, since its output is one longer than its input. Dafny's `prefix_sums` doesn't take it, as it takes none of B17-0's ranges: its integers and sequences are unbounded.
  - **Versions:** B17-0 becomes version 1.2, and B17-1, which takes `push`'s rule from B17-0, version 1.2 too.
- **Why:** M3's run of WP10's five harder ports found that a vector pushed past 2^63 − 1 elements made every later goal provable (ACTIVITY, 2026-11-02).
  - **How:** `push` had no goal, since `b17-0.md` §9 called that push an allocation failure. The encoding then stated both that the vector's length was 2^63 and that every vector's is below it.
  - **Who used it:** all 8 of Codex's passes in that run were this, and 2 in M3's first B17-1 run. A 16-line B17-0 module whose spec ensures y = 1 and y = 2 verified.
  - **Why one goal suffices:** `push` is the only runtime statement that grows a vector, and `seq-build`'s length is an `i64`.
  - **`prefix_sums`** verified only through the same gap: with 2^63 − 1 elements in, its `ensures` asks for a vector no program can return.
- **Alternatives:**
  - **Keep D29's reading and catch the trick in the harness,** for instance by running each verified program. The verifier would still prove false things, and an abort on some inputs only would still pass.
  - **No length range for a pushed vector.** Then a runtime `(len v)` could leave `i64`, and `law_vec_len_range` would be false.
- **Cost:** of the agents' 34 verified programs that push in M3's three B17 runs, 17 fail the new goal and would need their vector's length bounded, as the three suite programs above did. B17-1's 4 suite programs that push verify unchanged. Old runs can't be reverified against the new `b17c`, as after any change to it.
- **Touches:** D29; D107; D113; `docs/b17-0.md` status, opening, §1's worked example, §6, §7, §8 and §9; `docs/b17-1.md` status and §7; `docs/manual.md` §6 and `docs/manual-1.md`; WP5: `b17c/goals.py`; WP15: `b17c/interp.py`; `suite/accept/merge_sorted.b17`, `dedup_sorted.b17` and `prefix_sums.b17`; `b17c/test_verify.py`.

## D115 · B17-1's prompt worded as Dafny's, as a test · Accepted (amends D112)
- **Date:** 2026-11-03
- **Decision:** B17-1's prompt changes in two places, so a Codex-only run of WP10's five harder ports can show whether the prompt or the language holds Codex back.
  - **The first line** says "Write B17-1 code that verifies with no errors.", as Dafny's does, and no longer "passes b17c with every proof goal discharged".
  - **A new rule** says "If the check fails, b17c's diagnostics come back to you for repair." That's already how the harness works, and neither prompt said so.
  - **Nothing else changes:** B17-0's and Dafny's prompts, the manuals, the tasks and `b17c`. While it's in place, any B17-1 run gets the new prompt, Claude's included, and `b17_1_prompt_sha` records which one a run had.
  - **How the run is read, fixed before it starts.** The main measure is whether Codex attempts the proofs, against the rerun's figures: first rounds the size of its Dafny ones (9 of 10 there are over 7,000 characters, and 12 of 15 in the rerun under 4,000), a loop in each of the 6 maximum-flow samples, and rounds with no code (16 of 120).
    - **If it attempts them,** the wording was holding it back, and the new prompt stays. Its new rule then goes into Dafny's prompt too, and Codex's Dafny track of the five is rerun before pass rates are compared, since its 6 of 10 came without that rule.
    - **If it doesn't,** the wording isn't the cause, and the prompt goes back, so later runs stay comparable with the earlier ones. A smaller prompt is the next thing to test.
- **Why:** in the rerun with D114's hole closed, Codex verified none of 15, against 6 of 10 in Dafny, and mostly didn't attempt the proofs (ACTIVITY, 2026-11-02).
  - **What it did:** its median round was 637 characters against 24,383 in Dafny. None of its 6 maximum-flow samples wrote a loop, and 16 of its 120 rounds gave no code, against 1 of 72.
  - **The prompt is a difference to test.** Its replies echo the first line, in words such as "I can't provide code that I can honestly claim discharges every proof goal without running `b17c`". It has no tools in either language.
  - **The language and the tasks don't explain it alone.** On the first 10 ports its programs are about as long as Dafny's, and in Dafny it attempts these five.
  - **It's the cheapest explanation to test.** Without a change to `b17c` or the tasks, the rerun stays the baseline, and `reverify` still accepts it.
- **Alternatives:**
  - **One change per run.** That takes two runs to learn whether the prompt matters at all. If this one helps, the two changes can be separated then.
  - **The same wording for B17-0.** Its template is shared, but the seed tasks don't show the problem, and D112 keeps that track's prompt as it is.
  - **The rule in Dafny's prompt now.** Dafny's results would then need a rerun before anyone knows the rule matters.
  - **A smaller prompt first.** That's a bigger change, and what to cut from the manuals is a design question of its own.
- **Cost:** a run under this prompt isn't under the prompt of the earlier B17-1 runs, and if it helps, it bundles two changes.
- **Outcome, 2026-11-03:** Codex still didn't attempt the proofs (ACTIVITY, 2026-11-03), so the rule above sends the prompt back. The owner kept it instead, so this run is the baseline for the next test. Its rounds with no code fell from 16 to 2, but on maximum flow they gave way to helper specs restating the task's guarantee, not to attempts. The smaller prompt named above now looks a weak test, since nearly the same prompt gave programs as long as Dafny's on the first 10 ports. D116 replaces it.
- **Touches:** D14; D98; D112; D114; WP17: `gym/harness.py`, `gym/test_b17.py`.

## D116 · A worked long proof in B17-1's prompt, as a test · Accepted (amended D112 for one run; the example has come out)
- **Date:** 2026-11-03
- **Decision:** for one Codex-only run of WP10's five harder ports, B17-1's prompt gains a complete port, `suite/b17-1/accept/bfs.b17`, after the supplement, as "a worked example of a long proof".
  - **Nothing else changes:** D115's wording stays, so `20261103T171929Z-codex` is the baseline, and only the example differs. B17-0's and Dafny's prompts, the manuals, the tasks and `b17c` don't change.
  - **`b17-1/bfs` can't run** with its solution in the prompt, so the harness refuses it.
  - **How the run is read, fixed before it starts.** The main measure is whether Codex writes a loop on the maximum-flow tasks, `edmond_karp` and `push_relabel`, since it wrote none in any of three runs. It counts as attempting them if at least 3 of the 6 samples have a loop, meaning that the code of any of a sample's rounds has a `(while` form, as the earlier counts do. Recursive helpers don't count, and are reported apart. First rounds over 7,000 characters (1 of 15), rounds with no code (2 of 120), helper specs stating `is_max_flow` (27 of 48 maximum-flow rounds) and verified attempts are reported as well, and any verified program is audited on random valid inputs.
    - **If it attempts them,** not knowing what a long B17-1 proof looks like was holding it back. A worked long proof in the manual becomes a proposal, to weigh against what it adds to every prompt, and it counts as evidence for training (Bet 2).
    - **If it doesn't,** that isn't the cause either, and why Codex doesn't attempt these proofs stays open.
    - **Either way,** the example comes out after the run, since it gives away `bfs` and adds to every call. The work then moves on to the changes waiting on `b17c`, which this run holds back to keep its comparison clean.
- **Why:** three runs have ruled out the wording but not what's behind it.
  - **The same manual isn't the obstacle on easier tasks.** On the first 10 ports, nearly the same prompt gave final programs 1.1 times as long as Dafny's, and Codex verified 27 of 30. On these five, in Dafny, it writes programs up to 35,811 characters for maximum flow, and in B17-1 it has written no loop.
  - **What's left is a guess:** on hard tasks, Codex may lean on the proofs it already knows, which it has for Dafny and not for B17-1. The largest checked example in the manuals is 630 characters, against 19,112 for `bfs`. A complete long proof is the most direct way to test that.
- **Alternatives:**
  - **A smaller prompt,** which D115 named as the next test. Size doesn't stop it writing long programs on the first 10 ports, and what to cut is a design question of its own.
  - **`kruskal` as the example,** at 31 KB. It would give away most of `prim`.
  - **A port with no graph, such as `coin_change`,** at 12 KB. It would leak less, but a negative result would say less. `bfs` has 19 lemmas and 2 loops over a graph, so it's the strongest hint available that isn't one of the five, and a negative result then says the most.
  - **More rounds.** That helps attempts already under way, such as `dijkstra`'s, but not samples that return 0.
  - **The example in the manual now.** Every run would pay for it before anyone knows it helps.
- **Cost:** the prompt grows by about a third, from about 57 KB to 76 KB. It's help Dafny's prompt doesn't get, so a pass here isn't comparable with Dafny's. `bfs`'s shortest-path lemmas may help `edmond_karp` directly, so a loop in `push_relabel` says more than one there.
- **Outcome, 2026-11-03:** 1 of the 6 maximum-flow samples has a loop, below the 3 the rule asks for, and that one is an exhaustive search over flow matrices, not push-relabel. So by the rule, Codex still doesn't attempt maximum flow, and the example has come out (ACTIVITY, 2026-11-03). The rule's words "that isn't the cause either" go further than the run supports, though. Elsewhere the example changed a lot: 3 of 15 verified, all on `dijkstra`, against none of 45, and 8 of 15 first rounds over 7,000 characters, against 1 of 15. A worked long proof in the manual was therefore proposed anyway, on that evidence and not on the rule's, and the owner accepted it as D117.
- **Touches:** D8; D14; D112; D115; WP8; WP17: `gym/harness.py`, `gym/test_b17.py`.

## D117 · A worked long proof in B17-1's supplement · Accepted (amends D112)
- **Date:** 2026-11-03
- **Decision:** `docs/manual-1.md` gains a §11, the suite's `bfs.b17` in full, as "a worked example of a long proof", worded as D116's example was.
  - **`b17-1/bfs` stops being an M3 task,** since the prompt holds its solution, so M3's B17-1 track has 14 tasks. It stays in the suite as an accept program, and `test_manual.py` holds the supplement's copy to the suite's file.
  - **The prompt:** B17-1's grows by about 6,400 tokens per call. B17-0's doesn't change, since `docs/manual.md` doesn't.
  - **The next run,** which the owner starts, is Claude and Codex on WP10's five harder ports. It measures what the supplement does with E-PARSE-001's new note: for Claude, tokens per verified task, against 250k in the rerun, and for Codex, what it attempts and verifies, against 3 of 15 with D116's example. No rule is fixed for it. Whether the example stays is the owner's call, on the results.
- **Why:** a complete `bfs` in the prompt took Codex from none of 45 to 3 of 15, and its first rounds past 7,000 characters from 1 of 15 to 8 of 15 (D116). No other change tried has moved what Codex attempts.
  - **It's fair to the comparison, as D116's wasn't.** The manual is how B17 makes up for what models already know of Dafny (D8), and with `bfs` out of the task set, the example gives nothing away.
  - **Whether Claude gains is open.** Its costs are the question for B17-1 (2.4 times Dafny's tokens per verified task), and it may need fewer rounds or less thinking with a long proof to read. It also pays the extra input on every call.
- **Alternatives:**
  - **A new module written for the manual,** which would keep `bfs` as a task. That's a new long proof to write and keep verified, and it isn't what D116 tested.
  - **A shorter example.** It would cost less per call, but nothing shows a shorter one has the same effect.
  - **The example in the harness's prompt, as in D116.** The manual is what an agent reads outside the harness too, and in the harness it needed a refusal to run `bfs`.
- **Cost:** about 6,400 more input tokens on every B17-1 call. `bfs` leaves M3's B17-1 totals from here on, and earlier runs' results for it stand. B17-1 runs from here aren't under the prompt of earlier ones, and the change to `b17c` that comes with this means earlier runs can't be reverified.
- **Outcome, 2026-11-04:** the run is `20261103T220624Z-claude-codex` (ACTIVITY, 2026-11-04). Claude verified 15 of 15 at 212k tokens per verified task, against 250k, which is about 2.0 times Dafny's, against 2.4. Its programs do borrow from the example, sharing a median of 4 item names with it against 1, but that fall isn't shown to be the example's: the tasks moved different ways, and a permutation test within tasks gives a p of about 0.25. Codex verified none of 15, against 3 of 15 with D116's example, though its attempts stayed long. 4 of its 6 maximum-flow samples have a loop, and all 17 such rounds are exhaustive searches over flow matrices. Whether the example stays is still the owner's call.
  - **A correction:** the 6,400 tokens above are Codex's count. Claude's first calls grew by about 9,100.
  - **The owner's call, 2026-11-04:** the example stays.
- **Touches:** D8; D14; D112; D116; WP8: `docs/manual-1.md`, `b17c/test_manual.py`; WP10; WP17: `gym/harness.py`, `gym/test_b17.py`.

## D118 · A standing run-time audit of verified programs · Accepted
- **Date:** 2026-11-04
- **Decision:** `gym/audit.py RUN_ID` runs the verified B17 programs of an M3 run in the interpreter, on 25 random valid inputs, against a reference written separately in Python. Each program comes out `right`, or else `wrong`, `stuck` or `failed` on the first input that shows it.
  - **M3's write-ups run it,** and read every program it doesn't call `right`, before saying what a pass is worth.
  - **Each input has a limit of 500M steps.** One input in five is large, such as 10 to 12 vertices on the graph tasks and 8 on maximum flow, so that a program trying every answer runs out.
  - **All 34 tasks have a reference:** B17's 20 seed tasks and B17-1's 14 ports. `gym/test_audit.py` holds every suite solution to `right`, and has the audit fail a wrong answer, the length trick and an exhaustive search.
  - **`stuck` means read the program.** The limit can't name the cause. It's set just above the slowest real algorithm recorded, so a slower real one would come out `stuck` too.
  - **Not run:** Dafny's programs, so this doesn't reach what the comparison's other side verified, and the 6 recorded programs of `bfs`, which is no longer a task (D117).
- **Why:** a verdict says a program meets its spec, if the proof isn't vacuous. The length trick got past a write-up (D114). And the ported specs state no cost, with asymptotic proofs deferred (D30), so an exhaustive search verifies as well as a real algorithm does.
- **The evidence:** the eight B17 runs have 241 verified programs, 6 of them `bfs`'s. Of the 235 audited, 224 are `right` and the other 11 `stuck`, with none `wrong` or `failed`.
  - **Codex's 10 passes through the length hole,** all `stuck` on input 0.
  - **One of Claude's `kruskal` programs** from the first B17-1 run, which tries every sequence of n − 1 edges. Its proof is real. It's the first exhaustive search found among B17's verified programs.
- **Alternatives:**
  - **A limit of 20M steps,** which 222 of the 224 fit, and which stops a `stuck` program in seconds rather than a minute. But Claude's two other `kruskal` programs need about 400M steps, since they scan every edge at each of 200,001 possible weights. They're right, so that audit would have called them `stuck` in every rerun of that run.
  - **Reading the programs instead.** Reading found the trick, but the exhaustive `kruskal` went unnoticed from 2026-10-30 until this audit.
  - **Stating a cost in the specs.** D30 allows exact operation counts with ghost counters, but that changes the tasks, and so the comparison with Dafny.
- **Cost:** at the limit, the length trick takes about a minute and up to 2.3 GB, and an exhaustive search about two minutes. Each of the two slow `kruskal` programs takes about 13 minutes.
- **Touches:** D14; D30; D114; D117; WP17: `gym/audit.py`, `gym/test_audit.py`.

## D119 · B17's feedback ends at a whole diagnostic and says how many more · Accepted (amends D98)
- **Date:** 2026-11-05
- **Decision:** the limit stays at 6,000 characters. A B17 repair prompt holds the diagnostics that fit whole, in order, then one line: "Diagnostics not shown: N. Fix the ones above, and the next check will report on your new items."
  - **The first is always kept,** so there's one to act on. None recorded is longer than 1,591 characters.
  - **Dafny's track still gets a plain cut,** so its baselines stay comparable.
  - **Records still hold the feedback in full.**
- **Why:** a B17 diagnostic is JSON, a median of 436 characters per entry across all runs, so the same limit cuts B17 far more often: 21 of Codex's 161 repair prompts in the run of all 14 ports, against 2 of its 89 in Dafny. The cut fell mid-entry with nothing to say so, and the two times Codex noticed, it lost a round.
- **Alternatives:**
  - **Raising B17's limit.** It would show more, at more input per call, on top of a fixed prompt that's already the largest part of B17's cost.
  - **Compact JSON.** At the same limit, it would show 123 of the 536 diagnostics this cut leaves out, across all runs. It could apply to prompts over the limit alone, but agents would then see two formats, and about three-quarters of the 536 would still be left out.
- **Cost:**
  - **It shows no more diagnostics.** Those that fit whole are the same as before, and each cut prompt loses the part of the entry the old cut left in. What it adds is the count, and that a new check follows.
  - **Later runs differ from earlier ones.** A run's settings pin the harness's hash, so `--resume` won't mix the two. The effect isn't measured, and a rerun of Codex on the five harder ports would be a weak test, since its passes there have gone 3, 0 and 2 of 15 with an example.
- **Touches:** D98; WP17: `gym/harness.py`, `gym/test_b17.py`.

## D120 · What WP5's verification levels settle where D80, D88, D91 and §10 are silent · Accepted (refines D80, D88 and D91)
- **Date:** 2026-11-05
- **Decision:** building `docs/b17-1.md` §10 settled these readings. None changes what §10 says.
  - **What a proof rests on, for L2 (D80, D91):**
    - **A call's `ensures`** rest on that call's `PRE` goals too, besides the callee's `POST` goals or a lemma's goals.
    - **A loop invariant,** assumed in an arbitrary iteration and after the loop, rests on its `INV-ENTRY` and `INV-KEEP` goals.
    - **An `obtain`'s witness** rests on its ∃ goal. A `forall` statement's claim rests on its lemma's goals.
    - **A spec with no def** proves nothing, so a proof resting on its `ensures` doesn't count.
    - **A ghost-fn's equation that doesn't count** leaves its function declared, and its `requires` with it.
  - **The closure starts from every proved goal and only shrinks.** A goal leaves once it isn't proved without what rests on goals that have left. So a recursive def's `POST` goals, which assume its `ensures` at a recursive call, and a loop's `INV-KEEP` goals, which assume its invariants, may rest on themselves, as a proof by induction does.
  - **When tests run:** only when some goal isn't proved. A module whose goals are all proved is L3-S, with nothing left to test.
  - **Each run** has D59's defaults, 1,000,000 steps and a depth of 1,000.
  - **Which inputs are kept:**
    - An input is dropped when a `requires` clause is false or unknown, or its run reaches a spec with no def or ends in a limit.
    - A failure inside a `requires` clause, once the clauses before it hold, refutes that goal.
  - **Counts:** a goal's count is over every def's runs, so a goal that a callee and its caller both reach counts the inputs of each. A node that goals.py checks twice, a loop's condition or invariant, on entry and in an arbitrary iteration, has the second goal's count from the checks after a pass, so a loop that never passes tests none of them.
  - **A `seq-build`'s length,** n, is a fact only where its `BOUNDS` goal, n ≥ 0, holds. Under binders or in a ghost-fn's body, its facts were already guarded by n ≥ 0. Elsewhere, where its goal is generated, they now rest on that goal, so their text is unchanged, and where none is, as in a callee's `ensures`, they're guarded too. Otherwise, with every length at least 0, they would give the goal back once it didn't count.
  - **A value's type facts aren't traced** to the runtime goals that guard them, such as an `i64`'s range after `(set x (+ x 1))` and its `OVERFLOW` goal. Runtime code aborts where those goals fail (D80), and L2 needs every one of them to count anyway, so no level changes. But `uncounted` can leave out a proof that rests on such a goal.
  - **A lemma's claim** checked at a call (D57) can refute its `POST` goal, but never tests it.
  - **A proved goal that a test refutes** is listed as refuted and still counts as proved. Its proof may rest on a fact the run couldn't evaluate (D58), or show a fault in the encoding. Either is worth reading.
  - **The report's fields:**
    - `level`: `L0`, `L1`, `L2-S` or `L3-S`;
    - `tested`: each tested goal, with the number of inputs that evaluated it;
    - `untested`: each goal neither proved nor tested, refuted ones included;
    - `refuted`: each refuted goal, with the def, input and outcome;
    - `uncounted`: for L2, the proved goals whose proofs didn't count;
    - `may_abort`: D80's goals whose failure would abort, the `BOUNDS`, `OVERFLOW`, `DIV` and `FIELD` goals in runtime code that don't count for L2.
  - **`--level` or `--report`** makes `verify.py` work out the level. Without either, it does what it did, so M3 and the agent protocol are unchanged.
- **Why:**
  - **A call's `PRE`:** a callee's `ensures` hold only where its `requires` do. Without that, an L2 proof could rest on a callee's `ensures` at a call whose `PRE` is only tested, and the program could abort.
  - **A closure that only shrinks:** built up from nothing instead, it would count no recursive def's `POST` goals and no loop's `INV-KEEP` goals, so no module with a loop could reach L2.
  - **Tests only when needed:** at L3 there's nothing for them to show, and a module's runs can take minutes.
  - **D59's defaults:** a run stops at the same point on every machine, and no new constant is needed.
  - **Counts by pass:** with one count per node, a loop that never passes would have its condition's second goal tested by its check on entry. Codex's review found that overgrade.
  - **`seq-build`'s guard only where no goal is generated:** guarding every one would change the queries of 10 suite programs and 110 of M3's verified programs. This way none changes.
- **Cost:**
  - **Runs can be slow.** Over the suite's accept programs, at 400 draws each, `power`'s def took 366 seconds, since its ghost integers grow without bound, and `fib`'s 18.
  - **Random inputs rarely meet a graph task's `requires`.** At 400 draws, 7 of B17-1's 15 ports kept no input, all but one of them graph tasks, so their goals need proofs to count.
  - **Unchecked runs are slower:** recording which goals a run evaluates costs 3% to 5% on a loop of arithmetic, when no test is running.
- **Alternatives:**
  - **Tracing type facts** to the goals that guard them, so that `uncounted` is complete. It would mean provenance on every assignment, for a list that doesn't change a level.
  - **A smaller limit of steps for tests,** to make the slow runs cheaper.
- **Touches:** D57; D58; D59; D80; D88; D91; WP5; WP15; `b17c/verify.py`, `b17c/goals.py`, `b17c/interp.py`; `docs/b17-1.md` §10.

## D121 · The spec workbench, WP4b · Accepted (refined by D125)
- **Date:** 2026-11-05
- **Decision:** `b17c/spec.py` is the design spec's `mfl spec`. Each of its commands prints JSON, and exits 1 when it finds a problem.
  - **Vacuity checks:**
    - **The `requires` can hold:** for each spec and lemma, shown by a model from the solver or by one of D88's inputs. Each clause's own goals, that it's defined, are assumed, so a model is a point where they're defined. It's vacuous when the solver proves no input meets it, and that's a spec challenge.
    - **No spec's `ensures` clause is trivial:** a clause is trivially true when the solver proves it from the `requires` and the results' types alone. It isn't when the solver finds a model where it's false, or an input and an output D88 draws make it false. Otherwise it's unknown. Under a vacuous `requires` every clause would be trivial, so none is judged.
    - **A lemma's claim isn't judged:** it always follows from the lemma's `requires`, so proving one alone shows only that the lemma isn't needed.
    - **Definedness:** an `ensures` clause is read as the verifier encodes it, where an undefined term still has a value. So whether it's defined is left to the verifier's spec goals.
  - **Witness examples:**
    - **The inputs:** the three most readable distinct ones among the property tests' own (D80): the 100 they keep with a def, or D88's first 100 that meet the `requires` without one. Small integers come first, then more elements.
    - **With a def:** its output, from a checked run, is allowed only if every `ensures` clause evaluates to true there. Otherwise it's shown with the clause it breaks, or those that can't be evaluated (D58).
    - **Outputs a step away:** each the spec forbids, with the first clause it breaks, and each it also allows, which is a finding. A step drops, repeats or changes an element, swaps two, moves an integer by one, negates a boolean or picks another constructor.
    - **With no def:** if the solver proves that no output meets the `ensures`, that's a spec challenge. Otherwise D88 draws up to 1,000 outputs, and the first that meets them is shown. The solver rarely finds a model under the sequence axioms, so it can't show one exists by itself.
  - **Mutant rejection,** as the owner chose:
    - **A baseline:** the def must verify and pass its tests, or a mutant's failure needn't be its own.
    - **The mutants:** in the def's runtime code, each comparison, `+`, `-`, `and` and `or` changed to its neighbour, each integer literal moved by one, each `if`'s branches swapped, and each `set`, `set-idx`, `push` and `print` replaced by an empty block. Ghost code isn't changed, since it doesn't change what runs. A mutant that fails tier 0 is dropped.
    - **Killed** by a property test that refutes a goal, which names the goal's family, or else by the verifier, with a goal it doesn't prove.
    - **Survivors:** a mutant that verifies survives. It's compared with the def on the tests' inputs, and if any output differs, the spec allows that bug.
  - **Back-translation,** as the owner chose: Codex (`gpt-5.6-sol`), with the harness's flags and no tools.
    - **What it's shown:** the header, data types, ghost-fns, specs, lemmas without their proofs, the core library's ghost-fns and a short guide to the notation. Defs are left out.
    - **What it returns:** JSON with a plain-English paragraph for each spec, every spec named, and each way the specs and the header disagree. A reply of any other shape is an error.
    - **The record:** the reply isn't deterministic, so it's kept with the CLI, its version, the model and the prompt's hash.
  - **Signing,** as the owner chose: `sign FILE NAME REVIEWER` records the spec's hash (D46), the reviewer and the date in `FILE.signatures.json`, written atomically, by one signer at a time.
    - **What voids a signature:** a spec's hash covers the hashes of the items it refers to (D45), so editing it or a ghost-fn it uses voids its signature. Renaming it, its binders or a ghost-fn doesn't, since a hash ignores names.
    - **The report:** `unsigned FILE` lists the unsigned specs, and the trusted base report gains `unsigned_specs`.
  - **Errors** are JSON too, as `{"error": ...}`, but for a usage error, which prints the usage.
  - **Interface 9, version 0.1, Draft:**
    - **Spec signatures:** that file's JSON list of `{name, spec, by, date}`.
    - **Spec challenges:** `{kind, spec, spec_hash, query_sha256, verdict, input}`, where kind is `requires-unsatisfiable` or `no-output`, the query is the canonical one the solver proved, and only `no-output` has an input.
  - **Not built:**
    - **The design spec's fifth check,** agreement with a legacy reference, since there's no legacy code yet.
    - **A challenge that a spec contradicts another.**
    - **The pull-request view of witnesses that flipped.**
- **Why:**
  - **The tests' own inputs:** a reviewer sees examples drawn from what L1 tests, and small ones read fastest.
  - **Steps from the true output:** each is a likely bug's output, so a forbidden one shows a clause doing its job, and an allowed one shows where a spec is loose.
  - **A survivor must verify:** a test can't show a spec allows a bug, only that a mutant got past it.
  - **A limit on what mutants show:** a mutant keeps the def's invariants, asserts and measures, and a test or the verifier can kill it through them alone. So a weak spec can hide behind a strong proof, and only a survivor shows a spec is weak.
  - **Codex for back-translation:** Claude wrote the suite's specs and ports, so a different model reads them.
  - **Signing by hash:** there's no identity to bind a signature to until WP13's registry.
- **Touches:** D4; D21; D27; D28; D45; D46; D80; D88; WP4b; WP11; `b17c/spec.py`, `b17c/interp.py`, `b17c/verify.py`; interface 9.

## D122 · WP10 is done with the ports it has, and Verus becomes a baseline · Accepted
- **Date:** 2026-11-06
- **Decision:**
  - **WP10's done-when** becomes: ported benchmark tasks verify end to end and run as emitted Rust. It no longer names Dafny, Verus and Lean as the languages the ports come from.
    - **Done with its 35 ports:** the 20 seed tasks, in B17-0, and 15 of AlgoVeri's, in B17-1. Phase 1's gate checked all of them on 2026-11-06.
    - **More ports** join as later subsets, task sets beyond algorithms (D64) and M3 need them, as WP10's five harder ones did (D112). None is a prerequisite.
  - **Verus becomes a baseline, not a source of ports.** Before the Phase 2 gate, WP17's harness runs agents in Verus on AlgoVeri's Verus specs of the tasks M3 uses, so the gate's comparison with models writing Verus has a number.
  - **Lean** is neither. Its new problems are a source of tasks for WP11's curriculum, which needs specs to train on rather than verified ports, starting with the half whose code has no `Float`, `String` or `Char`.
- **Why:**
  - **AlgoVeri's three languages are one problem set:** each of its 77 problems ships `dafny_spec.dfy`, `verus_spec.rs` and `lean_spec.lean`. So every problem a Verus or Lean spec poses can be ported from its Dafny spec, as 15 have been, and the other two languages add no problem as sources.
  - **vericoding's Verus tasks are its Dafny problems again:** 2,165 of its 2,166 share a source problem with one of its Dafny tasks, so they add almost no problems. Whether their specs say the same isn't claimed.
  - **Its Lean tasks are partly new:** 4,200 of 6,368 share no source task with its Dafny tasks. 4,006 of those are FVAPPS, competition problems from APPS, and 1,983 of the 4,200 have `Float`, `String` or `Char` in their code (the preamble, helpers, definitions, theorems or postamble), types which `docs/b17-0.md` §11 leaves to later subsets. That's volume, which training needs and Phase 1's gate doesn't.
  - **Where Verus matters:** the Phase 2 gate compares a gym-trained model with off-the-shelf models writing Dafny or Verus, as the roadmap's table of phases states it, and D31 adds a model trained on Dafny. That needs agents writing Verus, which no port into B17 gives.
  - **What's left of a port's value:** another author's spec of the same problem can show where a port's spec says something else. That needs reading the other versions, which a port's review can do, not porting them.
  - **WP11 depends on WP10 (D21),** so the done-when as written held up one of the two paths to the Phase 2 gate for ports that add no task.
- **Alternatives:**
  - **Port AlgoVeri's Verus and Lean specs:** 154 files, each of a problem that also has a Dafny spec to port from.
  - **Port vericoding's Lean tasks now:** about half of the new ones use `Float`, `String` or `Char`, and as verified ports they'd add tasks to a gate that has passed, where WP11 needs them as specs.
  - **Keep the done-when, with WP10 in progress:** WP11 then waits on ports nothing uses.
- **Touches:** D21; D31; D64; D65; D112; WP10; WP11; WP17; `docs/roadmap.md`; `README.md`.

## D123 · WP11's scope: its reward, entry checks, held-out split and baseline · Accepted (amends D21's reason for WP11's edge on WP7; amended by D127 and D128)
- **Date:** 2026-11-09
- **Decision:** WP11 builds the training environment on WP17's harness in `gym/` (D28).
  - **What it doesn't do:** it trains no model, since that needs open weights and training compute (D13), which the owner's choices settle. And it ports no tasks: growing the pool is Phase 2's work, as WP10's further ports are (D122).
  - **The reward** for a reply to a task is the highest tier it reaches, computed by `gym/reward.py` the same way every time:

    | Tier | What `b17c` shows | Reward |
    |---|---|---|
    | Parses | the reply parses into the task's module | 0.05 |
    | Checks | tier 0 passes, and every spec has a def | 0.20 |
    | Some goals | 0.20, plus 0.30 times the share of parts proved, below | up to 0.50 |
    | Verified | every goal proved under D23's seeds, provisional while the solver is trusted (D24) | 0.80 |
    | Right | verified, and right within 20M steps on each of 25 held-out inputs | 0.90 |

    - **The weights are the design spec's placeholders,** tuned when training starts.
    - **No 1.00 tier yet.** The design spec gives it for meeting the spec's performance target, but no spec states one, since cost contracts are deferred (D29, D30). The step limit is a floor on speed, not a target.
    - **Every reward is recorded** with the reply's hash, the task's spec hash and `b17c`'s commit, so it can be recomputed when the verifier changes, as when D114 closed the length hole.
  - **Partial credit counts parts, not goals.**
    - **The parts:** each `ensures` clause of the posed spec is a part, and the reply's other goals together are one more. A pool spec has no clause that's a top-level `and` (entry check 1), so its parts don't depend on how its author grouped them. The test set's specs stay as M3 posed them, and 6 of the 34 have such a clause, so partial credit on them groups its conjuncts, and isn't compared across tasks.
    - **A part counts** when all its goals are in L2's closure (D80, D91): proved without resting on a goal that isn't.
    - **A clause also needs every runtime goal of the posed def, and of the defs it calls, in the closure:** the six families L2 requires (D80). A def that may not end meets every `ensures` on the paths that do, and one that may abort can rest a clause on a fact its failed goal guards, which the closure can't always drop (D120).
  - **Right on held-out inputs:**
    - **The inputs** are drawn from a secret kept outside the repository, so nothing a model could have read shows them.
      - **A task's seed** is an HMAC, under the secret, of the task's problem and spec hash, with one domain for inputs and another for choosing the pool's held-out slice.
      - **`gym/split.json` records the secret's hash.** Scoring won't run without the matching secret, and each reward records a hash of its inputs.
      - **On the gate's test set,** below, they come from D118's generators.
      - **On the pool's tasks,** they're D88's draws that meet the `requires`, chosen from the spec alone before any reply runs, as the workbench's are (D121). D88's property tests can't be reused as they are, since they drop an input whose run hits the step limit.
    - **The reference:**
      - **On the test set:** D118's, a checker written separately in Python for each task.
      - **On the pool:** the spec. Each reply runs as a checked run (D58), and is right on an input only when every `ensures` clause of the posed spec evaluates to true. A clause the interpreter can't decide on the reply's output leaves the reply at 0.80.
    - **The step limit is 20M per input,** where D118's audit allows 500M, since a reward is computed for every reply. D118 found that 222 of its 224 `right` programs fit. The two that don't scan every possible weight, so they'd stay at 0.80.
    - **A discrepancy scores 0:** a verified reply that's wrong on a held-out input, or ends in a runtime error a goal ruled out.
      - **It's recorded for triage.** It shows a hole in the verifier, a spec that says something other than the reference, or a bug in the interpreter or the reference.
      - **A reply that runs out of steps keeps 0.80,** since it isn't shown wrong. It's recorded too, since a hole in a termination proof would look the same, and rescored 0 if triage shows it never ends.
  - **The design spec's rules against reward hacking:**
    - **A reply can't edit its spec:** it's added to the frozen module (D98), and declaring the spec again is `E-TYPE-002`.
    - **`admit`, `assume`, unchecked FFI and `unsafe` aren't constructs in B17-0 or B17-1.** `(assume false)` as a statement doesn't parse, and written as a call it names nothing and fails tier 0.
    - **Spec challenges:** if the verifier is sound, neither of interface 9's two kinds can hold for a pool task. Check 2 shows its `requires` can hold, and check 3's reference def gives every input that meets it an output.
      - **So no reply is read as a challenge.**
      - **A challenge the workbench finds anyway** is recorded as a discrepancy.
    - **Held-out inputs** come from the secret, above.
    - **The kernel signs nothing yet:** D24 suspends that rule until the kernel exists.
  - **A task enters the pool when:**
    1. its module, with no def, passes tier 0, its spec doesn't list `panic`, as the harness already checks, and no `ensures` clause is a top-level `and`;
    2. `vacuity` shows its `requires` can hold, and judges no `ensures` clause trivial (D121);
    3. a reference def, written with the port, verifies;
    4. every survivor of `mutants` on that def whose output differs on the tests' inputs (D121) is a second answer the spec means to allow, recorded with the task, as `min_index`'s returning the last smallest element rather than the first is. At least one mutant must be tried: `mutants` changes only the def it's given, so a posed def that only calls a helper, as `lca`'s does, gets none, and fails this check until `mutants` reaches the defs it calls;
    5. the held-out draws keep 25 inputs on which the interpreter decides every `ensures` clause for the reference def's output.

    A pool task's spec needn't say what its source says, since the spec is the task. Whether D31's model trained on Dafny trains on the same problems is left to the decision that plans training. If it does, faithfulness matters, and each pool task keeps its source's Dafny spec beside it. AlgoVeri's and vericoding's tasks have one, and FVAPPS's don't.
  - **Tasks are named by problem.** Each task names its problem, and a reviewed table maps names across sources, such as a seed task and an AlgoVeri problem that pose the same one. The split holds out by problem.
  - **The held-out split,** frozen in `gym/split.json`:
    - **The gate's test set:** M3's 34 tasks, B17-0's 20 seed tasks and 14 of B17-1's ports. Each has a Dafny version, the 14 have AlgoVeri's Verus specs (D122), all have D118's references, and M3 has recorded runs of them. `bfs` isn't held out, since the supplement's worked proof of it is in every prompt (D117).
    - **The same problems:** a pool task posing a test-set problem is held out too, as AlgoVeri's `binary_search`, `gcd` and `insertion_sort` would be.
    - **A slice of the pool:** 1 problem in 10, chosen by the secret's HMAC of its name, held out to show how training carries over within the pool. The rule is frozen now and applies as tasks arrive.
  - **The in-context baseline:** Claude and Codex through the harness, 3 samples per task as M3 ran. It runs on the test set under the prompt then in force, with every reply scored and recorded. The pool's slice and the base model join as they arrive.
  - **The curriculum** is the pool. It covers algorithms, the one domain B17-0 and B17-1 reach (D65). The order is training's to choose.
  - **Done when:**
    - `gym/reward.py` scores replies by the table. `gym/test_reward.py` checks a reply at each tier. It also checks that:
      - padding with asserts, an `(assert false)`, a loop that never ends and an overflow before the `return` earn no more than a def that returns 0;
      - scoring won't run without the secret that matches `gym/split.json`;
      - declaring the spec again scores 0.05;
      - an output whose clause the interpreter can't decide stays at 0.80;
      - a discrepancy scores 0.
    - `gym/pool.py` runs the entry checks, and has run them on the 35 ports with the results recorded. The ports stay held out, so this tests the checks.
    - `gym/split.json` is frozen, and a test checks that no pool task shares a problem with a held-out one.
    - The baseline is recorded and summarized.
  - **After WP11, in Phase 2, the pool grows:**
    - **First, AlgoVeri's unported problems:** up to 62. 49 are ones the harness imports, and 13 are ones its importer skips as ill-formed, unsatisfiable or built on classes.
    - **Then vericoding's 2,334 Dafny tasks,** from eight sources, those whose types B17 has.
    - **Then FVAPPS's problems (D122).** Their theorems often fix an answer's shape rather than its value, as the first task's `solve_output_structure` does. So a port strengthens its spec from the problem statement until check 4 passes, and the examples most of them come with check it.
    - **Graph and tree specs need the workbench's reach first.** Like the 7 the workbench can't show satisfiable, they'd fail checks 2 and 5. The roadmap's plan closes them, rules 1, 2 and 4 through a decision of their own and B17-1's version 1.3. A `requires` with an ∃ that no guard bounds, such as `kruskal`'s connectivity, still fails check 5, since rule 3 is the workbench's alone.
  - **Not in WP11:**
    - the base model, the compute and the training itself;
    - a reward for D31's model trained on Dafny. The harness's Dafny verdicts give the parse, check and verified tiers, but partial credit and the held-out tier need a design of their own, with training's plan;
    - the design spec's other sources of tasks: clean-room ports, translated code with its tests, and spec-first self-play;
    - growing the pool.
- **Why:**
  - **A share of goals pays for hacks.** On `b17/abs`, `(return 0)` meets one of its two `ensures` clauses.
    - **A share of goals** pays it 0.35. It pays 0.49 when twenty `(assert (== k k))` come first, 0.40 for an `(assert false)` first, and 0.45 for a loop that never ends first. Every goal is assumed once generated (`docs/b17-0.md` §7), so the goals after `(assert false)` rest on it, and those after the loop are on no path.
    - **Parts in L2's closure** pay the four 0.40, 0.40, 0.30 and 0.20, and an overflow before the `return` 0.20.
  - **Every runtime goal for a clause:** a loop that never ends cuts off the paths after it without assuming anything, and a value's type facts aren't traced to the runtime goals that guard them (D120), so the closure alone can't keep a failed one from helping a clause.
  - **No top-level `and` in a pool spec:** otherwise `(and A B)` written as one clause or as two would pay differently. Splitting them when scoring would need a goal per conjunct, which the verifier doesn't make.
  - **The spec as the reference** needs nothing written per task. D118's references are a Python checker and an input generator per task, which the test set has and a pool of hundreds wouldn't.
  - **The interpreter, not the Rust binary, runs the held-out inputs.** Its steps are counted the same way every run, where a binary's time isn't, and WP7's differential tests already hold the binary to the interpreter's output. That changes D21's reason for WP11's edge on WP7, that "the differential and performance rewards run emitted code". The edge stays, and WP7 is done. If D123 is accepted, D21's heading names it, as it does D44, D62 and D65.
  - **Discrepancies score 0,** not 0.80. The design spec's table of risks gives zero reward for escapes, and a reply shown wrong that kept 0.80 would teach the hole it went through. A reply that runs out of steps may hide a hole in a termination proof, so it's triaged too.
  - **The secret outside the repository:** the design spec asks for held-out inputs no model has seen, and a model can read the repository, through a checkout now or through its training data if it's ever published.
  - **A reference def per pool task:** `mutants` needs one, and it rules out every challenge. The cost is that a task nobody has verified can't enter, so the pool is only as hard as its porters can verify.
  - **A survivor isn't always a loose spec.** On the 35 ports, `mutants` ran on 34 of the 35 ports' posed defs, the first 15 under D23's seeds and the rest under the canonical seed alone, for time. Of 825 mutants, tests killed 351 and the verifier 434.
    - **Two survivors' outputs differ,** in `min_index` and `longest_palindrome_substring`, and both are ties the spec allows: the last smallest element, or the last longest palindrome, rather than the first.
    - **On the 7 graph and tree specs no test ran,** since their draws keep no input. 29 of their mutants survived without being compared, which is check 5's gap again.
    - **`lca`'s posed def has nothing to mutate:** `mutants` changes only the def it's given, and `lca`'s work is in the `find` it calls.
    - **It's slow:** `edmond_karp` took 13 minutes and `push_relabel` 19, and `power` hadn't finished after 30 under the canonical seed alone.
  - **The test set** is what the gate compares: with Dafny for D31, with Verus for D122, with D118's references for the held-out tier, and with M3's recorded runs for the baseline.
  - **WP11 ports nothing:** D122 made further ports no prerequisite, and WP11's done-when names no pool size. Running the entry checks on the 35 ports tests them on specs already reviewed.
- **Alternatives:**
  - **A share of goals for partial credit,** as the design spec has it: padding, a failing assert and a loop that never ends all raise it.
  - **Only `TERM` goals required for a clause to count,** as first drafted: an overflow before the `return` then paid 0.30 rather than 0.20, and the closure would have to drop everything the overflow guards, which D120 says it can't always.
  - **A reviewed list of reward parts per task:** a reviewer's call for each task, where splitting at `and` is mechanical.
  - **A 1.00 tier for steps within a factor of a reference def's:** each task would need its fastest known def, and a right program with a different but sound algorithm could fail it on small inputs.
  - **D118's limit of 500M steps:** a reply that runs out takes a minute or more per input, for every reward.
  - **D118's references for every task:** a Python checker and an input generator written per task.
  - **Running the emitted Rust for the held-out tier:** its time isn't deterministic, and each reply would need a compile.
  - **Admitting tasks whose draws aren't decided, capped at 0.80:** they'd enter without the check that catches a discrepancy.
  - **Porting the first pool within WP11:** up to 62 ports would hold up WP11's done-when, which names no pool size.
  - **Waiting for compute before building WP11:** WP11 needs none, and the Phase 2 gate needs both.
- **Touches:** D13; D21; D23; D24; D28; D29; D30; D31; D58; D65; D80; D88; D91; D98; D114; D117; D118; D121; D122; WP4b; WP7; WP11; WP17; `gym/`; `docs/roadmap.md`; `README.md`.

## D124 · A reply a safety classifier stops is a failed call, and a call gets 45 minutes · Accepted
- **Date:** 2026-11-20
- **Decision:** the harness changes two settings, from WP11's baseline.
  - **A reply a safety classifier stops is a failed call,** not the agent's, so `call_cli` retries it with a fresh call, and a resume retries it after that.
    - **Claude Code's own handling is off.** Its two responses to a stop are disabled with `CLAUDE_CODE_DISABLE_REFUSAL_RETRY` and `CLAUDE_CODE_DISABLE_REFUSAL_FALLBACK`. One continued the call once, telling the model not to write the stopped reply again, even reworded. The other had another model answer. A run's `meta.json` records them with the CLI's command.
    - **A stop that gets past them still fails the call:** Claude Code's result counts it in `safety_stops`, or the result or a message has the stop reason `refusal`.
  - **So does a reply another model wrote, for whatever reason:** the result names more than one model. Claude Code switches models for an overload or a missing model only to a configured fallback, which the harness doesn't set, so this should come only from a stop.
  - **A call gets 45 minutes,** not 30. The backstop on a verification stays at 2 hours, as before.
- **Why:**
  - **The stops measured Claude Code's handling, not the model's work.** In the baseline, 8 of Claude's replies say a classifier stopped the previous response, and decline to write it again. Their words match the note Claude Code adds when it continues: not to produce that content again, even reworded. 5 were first replies that counted. 6 more replies record a second model, `claude-opus-4-8`, which fits Claude Code's fallback after a stop, though the records can't show the cause. A fresh call doesn't carry the instruction not to write the reply again.
  - **47 of Claude's calls in the baseline timed out at 30 minutes,** 44 of them on the maximum-flow tasks, where replies are longest. One sample got no reply after its first round, its round-1 call failing all 21 tries, 17 of them on the timeout.
- **Alternatives:**
  - **Leaving Claude Code's handling on and detecting the replies:** the continuation costs a call, and its reply is shaped by the instruction it carries.
  - **Detecting a stop by the reply's words,** as the baseline's 8 say it: `safety_stops` and the stop reason are Claude Code's own record of it.
  - **Counting a stop as the agent's:** a run would then measure the classifier on these tasks, which the M3 comparison isn't about.
  - **No limit on a call:** a call that hangs would hold up a run with no end.
- **Cost:**
  - **A run can't resume across it.** A run's settings pin the harness's hash.
  - **Runs before it and after it differ** on the three tasks the classifier stopped. Claude's rerun of them under D124 is its baseline there.
  - **A task the classifier always stops gets no reply,** and shows up as a sample with no attempt done, not as a 0.
  - **A slow call waits longer** before its retry.
- **Touches:** D123; WP11; WP17: `gym/harness.py`, `gym/test_b17.py`.

## D125 · Four rules for the specs whose `requires` the workbench can't show can hold · Accepted (refines D58, D88 and D121; refined by D126)
- **Date:** 2026-11-23
- **Decision:** the interpreter, the property tests and the spec workbench take four rules. The plan is in the roadmap's Phase 1 work outside the gate, from a prototype on 2026-11-06 (ACTIVITY).
  - **1. A ghost-fn call in a guard is unfolded,** in both subsets. A conjunct of a quantifier's guard (D58) that calls a ghost-fn is replaced by the ghost-fn's body, with the arguments substituted for its parameters and the body's own binders renamed apart. That holds when:
    - the ghost-fn isn't recursive and has no `requires` or `decreases`, which unfolding would skip;
    - each argument is a variable or a binder, so unfolding skips, repeats or delays no evaluation that could fail;
    - no argument but the quantifier's own binders, which take their values later, is unknown when the quantifier is reached. A call with an unknown argument is unknown (D58), and the body might not read it.

    A call the body brings into the guard is unfolded in turn, under the same conditions. B17 rejects mutual recursion (`E-TERM-002`), so this ends.
    - **Only where D58 finds one of a quantifier's binders with no finite range, and no point decides it:** the quantifier is then evaluated again, rewritten by this rule. So no quantifier D58 decides changes. Without the second condition, a rewritten form could meet an undefined point in a branch D58 couldn't range over, before the point that decided it. An unknown inside its body doesn't count, so nested quantifiers aren't evaluated again at every level.
    - **An ∃ in a `forall`'s guard becomes more binders of the `forall`:** `(forall (xs) (=> (and A (exists (ys) B) C) P))` is evaluated as `(forall (xs ys) (=> (and A B C) P))`, with each of ys renamed, with its occurrences in B, to a name the rewritten quantifier doesn't otherwise use. In two-valued logic, the first holds at every point exactly when the second holds at every value of ys. Under D58's unknowns, the second can be unknown where the first is true, when B is unknown at one value of ys and true at another, but it never gives a value the first doesn't.
    - **Binder order:** binders are fixed one at a time. The next is the first, in declaration order with lifted binders after the `forall`'s own, whose range is finite with the binders already chosen fixed and every other binder unassigned. If none is, the quantifier is unknown, as under D58. This amends D58's declaration order, in a rewritten quantifier only, since lifted binders need it: `has_edge`'s `i` bounds `v` and `w`, though it's declared after them.
    - **What it reaches:** the bound on weights or capacities in all six graph specs, `(forall ((u int) (v int) (w int)) (=> (has_edge g u v w) …))`, which the two maximum-flow specs write with `has_capacity` and `c`. Each body is an ∃ over `i` whose guard bounds `u` by `(len g)` and `i` by `(len (idx g u))`, and equates `v` and `w` with the parts of `u`'s `i`th edge. So the binders are fixed as `u`, `i`, `v`, `w`, and the bound is evaluated once at each edge, as D58 already bounds a binder equated with a term.
  - **2. An equivalence under `forall` is split,** in both subsets. `(forall (xs) (== A B))`, with A and B booleans, is evaluated as `(forall (xs) (=> A B))` and `(forall (xs) (=> B A))`, both evaluated whatever the first gives.
    - **The condition:** every conjunct of A and of B is one that can't fail (D58, D102), with only xs unassigned.
    - **The result:** false if either half is, otherwise unknown if either is, and otherwise true.
    - **Why nothing is hidden:** a point a half skips makes its guard false at a conjunct that can't fail. The other side can't fail there either, so no skipped point could have been undefined.
    - **What it reaches:** `is_segment_tree`'s `(forall ((k int)) (== (contains (view n) k) (and (<= (field n low) k) (< k (field n high)))))`.
  - **3. The workbench searches for an ∃'s witness** when its `vacuity` check (D121) evaluates a `requires` on one of D88's inputs and meets an ∃ whose binder no guard bounds.
    - **The candidates,** for an ∃ with one binder of type `int`, `bool`, or a sequence of either:
      - for `int`: the integers in the values of the body's free variables, and 0, sorted, each once;
      - for `bool`: `false`, then `true`;
      - for a sequence: sequences of those, shortest first, then in lexicographic order.
    - **The budget:** up to 1,000 candidates each time the ∃ is evaluated. Like a run's fuel (D59), it's a setting.
    - **The result:** the first candidate at which the body is true makes the ∃ true. Running out of candidates leaves it unknown. So does a binder of another type, or more than one binder.
    - **Only where no point it skips can be undefined:** D58 evaluates every point so that an undefined one is found, and stopping at a witness skips the rest. So the search runs only in a clause the verifier proves defined everywhere:
      - every goal that the clause is defined, its calls' `requires` included;
      - every goal of each ghost-fn it reaches, directly or through others: the well-definedness of its `requires`, measure and body, and its termination;
      - each proof counting for L2, so resting on no goal that isn't proved (D91).

      The core library's ghost-fns are total on their parameter types, as its header states, so they add no goals.

      `kruskal`'s and `prim`'s connectivity clauses are expected to qualify: the prototype found the verifier proves `nodes_have_path`'s and `path_follows_graph`'s 2 `BOUNDS` goals each. Building rule 3 checks the rest.
    - **Not in checked runs or property tests,** where the ∃ stays unknown. So `kruskal`'s and `prim`'s defs still get no property test.
    - **What it reaches:** connectivity in `kruskal` and `prim`, `(forall ((u int) (v int)) (=> … (nodes_have_path g u v)))`, an ∃ over paths.
  - **4. An integer parameter is drawn within its `requires`' bounds,** in B17-1's property tests (§10).
    - **The bounds:** when a draw reaches an `i64` parameter at depth 0, the `requires`' clauses are read as one guard, their `and`s flattened in order, as D58 reads a guard. The parameters drawn so far are fixed, and the rest are unassigned binders. The leading conjuncts that can't fail bound the parameter, relations with later parameters included.
    - **The draw:** the range is intersected with `i64`'s, and one word from the stream gives `lo + next() mod (hi − lo + 1)`.
      - **An empty range** drops the draw at once, as a `requires` that fails would: the parameters after it aren't drawn, and the next draw starts where the stream stopped.
      - **Reading the bounds** takes no word. Each parameter's reading is a checked evaluation of the conjuncts with its own D59 default fuel, shared with nothing else. A conjunct that runs out of it ends the list, as one that might fail does, rather than ending in `limit`.
      - **A parameter with no finite lower and upper bound** is drawn as now, and so is an `i64` inside a vector, tuple or data value.
    - **What it reaches:** the maximum-flow specs' `s` and `t`, each in `[0, (size graph))`, and `query`'s `ql` in `[low, high)` and `qr` in `(ql, high]`, from the tree's bounds. Drawn as now, they rarely land in range together.
  - **Versions:** rules 1 and 2 join `docs/b17-1.md` §8's checking rules, and rule 4 changes §10's draws, so B17-1 becomes version 1.3.
    - **B17-0's text says nothing about checking,** which D57 and D58 define for the tools (D102). So it stays at version 1.2, though rules 1 and 2 hold in both subsets, as D102 does.
    - **Rule 3 is the workbench's own** (D121).
  - **Done when:**
    - all 40 of the suite's specs are shown satisfiable;
    - rules 1–3 each have a test where they decide a quantifier and one where they leave it unknown, such as a ghost-fn with a `requires`, which isn't unfolded;
    - rule 4 has golden draws for a fixed seed;
    - every suite label, the Rust backend's differential runs and the interpreter's other results are unchanged;
    - L1's results and refutations on the suite are recorded before and after, and WP11's entry checks are rerun on the 35 ports.
- **Why:**
  - **WP11's pool:** D123's entry checks need `vacuity` to show that a `requires` can hold (check 2), and D88's draws to give 25 held-out inputs (check 5). So no spec of these shapes can enter the pool. Besides the ports, AlgoVeri's unported problems include 6 more on graphs and 2 more on segment trees, whose specs this decision hasn't checked.
  - **L1:** D88's property tests drop a draw whose `requires` is unknown, so they keep no input for the 7 defs, and L1 tests none of them.
  - **The specs aren't vacuous:** the self-checks' 25 inputs to these defs meet every clause, checked by hand. The interpreter can't evaluate 10 of their clauses: the bound in all six graph specs, `is_segment_tree`'s equivalence, and connectivity in `kruskal` and `prim`.
  - **The solver doesn't fill the gap:** under the encoding's quantified axioms, Z3 returns no model for any of the 40 specs.
  - **The prototype**, on 2026-11-06:
    - **With rules 1–3,** every `requires` clause of the 7 evaluated true on the self-checks' inputs. The draws then found an input for 4 of the 7, each a graph of one vertex with no edges.
    - **With rule 4,** they found one for the other 3: a graph of two vertices with no edges and `s` 0 and `t` 1, for both maximum-flow specs, and a segment tree of one leaf at the top of `i64`'s range.
    - **Codex's review of the plan** set the rules' conditions: which calls rule 1 unfolds and in what binder order, which sides rule 2 splits, rule 3 limited to the workbench and to clauses proved defined, and how rule 4's draw consumes the stream.
  - **Each rule keeps D58's guarantee:** a skipped point makes a guard false at a conjunct that can't fail. For rule 3, it's that the verifier has proved the clause defined everywhere.
- **Alternatives:**
  - **An input the reviewer gives to `vacuity`:** it would show any `requires` can hold, by hand. But it gives the property tests and the pool's held-out inputs nothing, since those must be drawn. It stays the way to cover what the rules don't reach, as a further change.
  - **Rewriting the specs for D58:** writing `has_edge`'s body into each bound would reach the six bounds. But it changes frozen ports away from AlgoVeri's shape, every new graph port would need the same, and connectivity has no such rewrite.
  - **Rule 3 in checked runs too,** under the same condition. `kruskal` and `prim` would then get property tests. But a run's outcome would rest on the verifier's results, which no run's does today, and the search would run at every clause it reaches. That would be a further decision.
  - **More draws:** with rules 1–3, D88's 10,000 draws found no input for the other 3, which need two or more parameters to land in narrow ranges set by the `requires`.
- **Cost:**
  - **Inputs change:** rule 4 changes the draws for every B17-1 spec whose `requires` bounds an `i64` parameter, or has a leading conjunct that's already false when one is reached, since such a draw now stops there. So L1's results, the witness examples and the pool's held-out inputs change for those specs, and they're recorded before and after. No recorded reward changes: the pool has no task yet, and the test set's held-out inputs are D118's, run unchecked.
  - **B17-1 is amended a third time,** to version 1.3, after D113 and D114.
  - **Step counts rise** where rule 1 applies, since such a quantifier is evaluated twice. No outcome D58 decides changes.
  - **The workbench is slower** where rule 3 searches, by up to 1,000 candidates each time an ∃ is evaluated, within a run's fuel.
  - **Not covered:** a `requires` whose inputs are all larger than the draws make, an ∃ whose witness is past the budget, and an ∃ with several binders or a binder of another type.
- **Touches:** D57; D58; D59; D88; D102; D121; D123; WP4b; WP11; WP15; `docs/b17-1.md` status, §8, §10 and §14; `b17c/interp.py`, `b17c/spec.py`, `b17c/test_interp.py`, `b17c/test_spec.py`; `gym/pool-ports.jsonl`.

## D126 · A quantifier over a sequence of integers or booleans ranges over the sequences its guard bounds · Accepted (refines D58, D102 and D125)
- **Date:** 2026-11-24
- **Decision:** in B17-1, the interpreter gives a binder of type `(seq int)` or `(seq bool)` a finite range where its guard's leading conjuncts bound the sequence's length and elements. Today such a quantifier is unknown unless membership bounds it (D102).
  - **The binder:** x, in a `forall` or `exists`, that D58's and D102's reading leaves with no finite range, read again by this rule. A membership conjunct `(contains E x)` among the leading conjuncts leaves x to D102 alone. A binder of any other sequence type, such as a sequence of sequences or of tuples, is unknown as now.
  - **Where it applies:** wherever D58 reads x's range, in D58's binder order or in a quantifier D125 rewrote, in that one's, with the binders already fixed and the rest unassigned. The guard's conjuncts are read flattened and in order, as D58 reads them. In reading x's range only, two more kinds of conjunct can't fail. They bound only x, so no other binder's range changes.
    - **A length bound:** `(op (len x) E)` or `(op E (len x))`, with op a comparison and E an expression that mentions no unassigned binder and is defined here. It bounds x's length as D58 bounds an `int` binder, and `!=` bounds nothing, as in D58. The length is at least 0 in any case.
    - **A `forall` over x's positions:** `(forall (js) (=> G B))`, where x is the only unassigned binder it mentions besides js, and:
      - each of js is an `int`;
      - G is an `and` of comparisons. Each side is one of js, an integer literal, an expression that mentions neither js nor an unassigned binder and is defined here, or `(len x)` or `(len x)` less a non-negative literal. Those last two appear only as the greater side of an inequality, as in `(< i (len x))` or `(> (len x) i)`;
      - D58 reads a finite range off G for each of js, at every length of x;
      - B is an `and` of comparisons, each side a sum or difference of reads `(idx x e)`, js, integer literals, and expressions that mention neither js nor an unassigned binder and are defined here. Each e is one of js, or one of js plus an integer literal, and G keeps it within 0 and `(len x)` − 1 at every length of x;
      - x appears only in those places.

      It can't fail: D58 bounds each of js, so the `forall` evaluates to `true` or `false` at every sequence, and every index it reads is in range. And it's false at every sequence that extends one where it's false. `(len x)` is only an upper bound in G, so a longer sequence admits every point a shorter one does, and the elements read at those points are unchanged.
  - **The elements' range:** for `(seq bool)`, `false` then `true`. For `(seq int)`, the integers within every bound from a one-binder `forall` over x's positions whose G gives its binder i the range 0 to `(len x)` − 1. Its B's comparisons between `(idx x i)` and expressions that mention neither i nor an unassigned binder bound every element, read as D58 bounds an `int` binder. They're taken in ascending order. With no finite lower and upper bound, x has no finite range, as now.
  - **The search:** breadth first, from the empty sequence. Each length's survivors, in order, are extended by each element value, in order. A sequence survives when every `forall` over x's positions among the leading conjuncts is `true` at it, evaluated in guard order, and it's dropped at the first that's `false`. The survivors whose length the length bounds admit are x's points, in the order built. The search ends after the greatest length the bounds admit, or at the first length with no survivor.
    - **Its fuel:** each reading of x's range has D59's default fuel, 1,000,000 steps. Each sequence built costs a step, and each evaluation its steps.
    - **Shared with nothing:** the reading's evaluations have their own fuel, ghost-fn memo and call depth, which it discards when it ends, and they're quiet, as D125's rule 4 reads bounds, so they record no goal, outcome or unchecked clause. A set built by `iset-of` outside the reading, kept as its predicate (D113), tests no member in it: its membership is unknown there. So a run's steps and L1's tested goals are what the points' own evaluations make them.
    - **Giving up:** running out of that fuel, or a `forall` over positions that comes out other than `true` or `false`, leaves x with no finite range, as now. So D58's, D102's and D125's outcomes stand, and D125's rules apply as they do today. With no upper length bound and no `forall` over positions, every sequence survives at every length, so the search gives up at once, as it would on running out.
    - **The points cost the run's fuel,** as any quantifier's do (D59), and each is evaluated as D58 evaluates a point.
  - **Why it hides nothing:** a sequence the search skips has a length the length bounds rule out, or an element outside the elements' range, or extends a sequence at which a `forall` over x's positions is false. In each case the guard is false at a leading conjunct that can't fail, which is D58's condition for skipping a point.
  - **D125's rule 1, in its re-evaluation only, also unfolds an ∃ whose body is one ghost-fn call:** the call is the guard's one conjunct, under rule 1's conditions, and the ∃'s body becomes the unfolded conjuncts, as for an ∃ whose body is an `and`. D58's first reading is unchanged: it reads a guard off an ∃'s body only when that's an `and`. `bipartite_check`'s `(exists ((colors (seq bool))) (is_valid_coloring g colors))` and `jump_game`'s path are one call.
  - **What it reaches:** 6 of the 11 AlgoVeri problems that state their result with a quantifier over sequences. Counted by a sketch of the search at the draws' largest size, 8 elements (D88):

    | Problem | Binder | Bounded by | Sequences built | Points |
    |---|---|---|---|---|
    | `house_robber` | the houses robbed, `(seq int)` | each in [0, n), each at least 2 past the one before | 441 | 55 |
    | `longest_increasing_subsequence` | the indices, `(seq int)` | each in [0, n), increasing | 2,049 | 256 |
    | `jump_game` | the path, `(seq int)` | each in [0, n), increasing, at least 1 long | 2,049 | 255 |
    | `knapsack_01` | the items taken, `(seq bool)` | n long | 511 | 256 |
    | `bipartite_check` | the colouring, `(seq bool)` | n long | 511 | 256 |
    | `linearsys_gf2` | a solution, `(seq int)` | as long as a row, each 0 or 1 | 511 | 256 |

    Their ports shape the specs for it, each saying what its Dafny source says:
    - **Rule 1's arguments:** a predicate is passed binders and variables, such as `nums` for `house_robber`'s `is_valid_robbery` rather than `(len nums)`, so that rule 1 unfolds it.
    - **`jump_game`:** `is_valid_jump_path`'s `if |path| < 1 then false else …` becomes one conjunction, in this order: the `forall` keeping each element in [0, n), the `forall` that each step moves forward, `(>= (len path) 1)`, the two endpoints, and last the `forall` that each step is within reach. Dafny's step clause is split in two for it, since `path[i+1] <= path[i] + nums[path[i]]` reads `nums` at an element, which might fail.
    - **`linearsys_gf2`:** `x[i] == 0 || x[i] == 1` is written `0 <= x[i] <= 1`, the same over integers, since an `or` bounds nothing (D58).
  - **What it doesn't reach:**
    - **`k_smallest`:** at 8 elements a permutation's search builds 554,249 sequences, each costing a step and its evaluations, past its fuel. And the sorted sequence is bounded only through an ∃ in its guard, which rule 1 lifts only from a `forall`'s.
    - **`cycle_detection`, `topological_sort`** and the ported path specs, `bfs`, `dijkstra`, `bellman_ford`, and `kruskal`'s and `prim`'s connectivity: a path's elements are bounded only through `has_edge`, a call, and a graph with a cycle has paths of every length.
    - **`knapsack_unbounded`** and the ported `coin_change`: no conjunct bounds a count from above.
    - **`max_matching`:** it quantifies over sets of pairs, with a `forall` inside an `exists`.
    - **Sequences of other types,** such as `edmond_karp`'s and `push_relabel`'s flows and `kruskal`'s edge lists.
  - **Versions:** the rule joins `docs/b17-1.md` §8, so B17-1 becomes version 1.4. B17-0's binders are `int` or `bool` (D68), so it stays at version 1.2.
  - **Done when:**
    - the rule has tests: a quantifier over each kind of sequence that it decides; one it leaves unknown because a `forall` over positions reads an index its guard doesn't keep in range; and one whose search runs out of fuel;
    - every suite label, the Rust backend's differential runs and the interpreter's other results are unchanged, or each change is listed. None of the suite's sequence binders meets the conditions, so none is expected;
    - the six problems are ported to `gym/pool/algoveri/` with reference defs, and their entry checks are recorded. On each input check 5 keeps, every `ensures` clause is decided. Whether each enters rests on its other checks and on D88's draws: `linearsys_gf2`'s `requires` asks for a matrix of 0s and 1s, which the draws rarely make.
- **Why:**
  - **WP11's pool:** 11 of the 39 AlgoVeri problems that pose no test problem state their result with a quantifier over sequences. The interpreter leaves such a clause unknown, so no reference's output is shown right and none can pass check 5 (D123). The reward's 0.90 tier would be out of reach on them too.
  - **The draws are small:** D88 draws vectors of at most 8 elements, so where the guard bounds a sequence by the input's size, it admits few: at most 256 points in each of the six.
  - **Sound by D58's argument:** the search skips only sequences at which the guard is false at a leading conjunct that can't fail.
  - **D125's rule 3 doesn't cover it:** it searches sequences of `int` or `bool` for an ∃'s witness, but in the workbench only, stopping at the first, in clauses the verifier proves defined. Check 5's checked runs evaluate every point.
- **Alternatives:**
  - **A reference checker for each task,** as D118 wrote for the test set. It would cover all 11, but each needs writing and review, and D123 chose the spec as the pool's reference so that tasks need none. It stays the way to cover what this rule doesn't, as a further decision.
  - **Every sequence up to a length,** such as the draws' 8, without reading the guard: a longer sequence the guard admits would be skipped, so a `forall` could be called true where it's false. D102 rejected enumerating whole types for the same reason.
  - **Length and element bounds only,** with no `forall` over positions to prune: enough for the three over booleans or 0s and 1s. But the other three would search every sequence of up to 8 elements, each in [0, 8): 19,173,961 of them.
  - **Boolean masks for the witnesses,** which Codex's review suggested: `house_robber`'s houses, `longest_increasing_subsequence`'s indices and `jump_game`'s path written as an n-long `(seq bool)` of the positions chosen. All six then need only length and element bounds, with no `forall` over positions to prune and at most 256 points each. But those three specs would state their witness differently from their sources, with ghost-fns to read the choice back, so each port says more that its review must check, and a later spec over indices or paths would need the same rewrite.
  - **Stopping at a witness in checked runs,** as rule 3 does in the workbench, in clauses the verifier proves defined. With a search of paths through `has_edge`, it would reach `cycle_detection` and `topological_sort` on a graph with a cycle. But a run's outcome would then rest on the verifier's results, which D125 left to a further decision.
- **Cost:**
  - **B17-1 is amended a fourth time,** to version 1.4, after D113, D114 and D125.
  - **Checked runs take more steps** where a quantifier newly has a range: up to 256 points in each of the six's clauses at 8 elements, besides the search's own fuel.
  - **Results change** only where a sequence binder newly has a range. A clause unknown before may be decided, or may meet an undefined point, which is reported as D58 reports one.
  - **Ports shape their specs,** as above, each saying what its Dafny source says.
  - **Not covered:** the 5 problems above, and vericoding's 17, whose specs this decision hasn't checked.
- **Touches:** D58; D59; D68; D88; D102; D123; D125; WP11; WP15; `docs/b17-1.md` status, §8 and §14; `b17c/interp.py`, `b17c/test_interp.py`; `gym/pool/algoveri/`, `gym/pool.jsonl`.

## D127 · Pool specs say what their problems mean, no trivial answer meets one, and vericoding's next tasks come hardest first · Accepted (amends D123)
- **Date:** 2026-11-29
- **Decision:** four rules for growing WP11's pool, from what its first vericoding batch showed. 9 of its 17 ports' specs are met by an answer their intent rules out, and so is the spec of `counting_bits`, which was set aside. 8 of the 9 failed check 4. `lcm_int` entered, since none of its mutants gives a different answer.
  1. **A port strengthens a weak spec from its problem's intent,** as D123 already has FVAPPS's ports do.
     - **The intent** is the source's problem statement. Where the source has none, or only a stub such as "Process input.", the intent is the problem the method's name and its source name, as that problem's own statement gives it: LeetCode 27 for `remove_element`, and NumPy's documented `argsort` for `argsort`. The write-up quotes the statement it used. A task with neither isn't ported.
     - **A spec is weak** when an answer meets it that the intent rules out. Checks 4 and 6 show some such answers, but they're evidence, not proof: passing them doesn't show that a spec says all its intent does.
     - **What the port adds:** where the intent fixes one answer, the spec fixes it, and where the intent allows several, the spec allows them all. If check 4 then finds a survivor giving an answer the intent allows, the survivor is listed in `ALLOWED`. Take `argsort`: tied elements' indices in another order stay allowed, and an index repeated is what the strengthening rules out.
     - **The source's Dafny spec stays as it is,** beside the port, as D123 says. So the B17 task and its Dafny source then pose different tasks. The write-up lists what each port adds. If D31's model trains on the same problems, the decision that plans training can then strengthen their Dafny specs the same way.
     - **The header says what the strengthened spec says,** as the first batch's headers do.
     - **An independent review**, recorded with the batch, checks each added clause against the intent. It checks that the clause says something the intent says, and that it rules out no answer the intent allows.
     - **A strengthened spec has a new hash,** so its held-out inputs and its record in `gym/pool.jsonl` are new too (D123). No reward has been recorded on a pool task yet.
  2. **A sixth entry check: no trivial answer meets the spec.**
     - **What it tries:** defs of the posed spec whose body is one `return`, of one candidate for each result. A result type's candidates are:
       - for an `i64`: 0, 1, −1, and each other integer literal in the posed spec, each value once;
       - for a `bool`: `true` and `false`;
       - for a vector: `(vec-new)`;
       - for a tuple: each combination of its fields' candidates;
       - for a data type: each constructor that takes no fields. A constructor with fields is applied to each combination of its fields' candidates. Inside a constructor's fields, at any depth, as in a tuple that is a field, a data type gets only its field-less constructors and the parameters of its type, so the candidates are finite;
       - for any type: each parameter of that type. A slice can't be a result, so a slice parameter is never a candidate.
     - **Which defs:** every combination of the results' candidates, in the order listed and in the results' order, up to 1,024 defs. A def that fails tier 0, such as one returning the same vector twice, isn't counted.
     - **It fails** when any of those defs verifies under D23's seeds, and the failure is recorded with the def.
     - **It also fails** when a result type has no candidate or the combinations pass 1,024, so a task whose check 6 is incomplete doesn't enter. When D127 was written, every task `gym/pool.py` checks had candidates, and none needed more than 126 defs, `segmenttree_modify` the most. As built, `segmenttree_build`'s bound adds a literal, and it needs 216, the most now.
     - **A trivial answer the intent allows still fails it:** a task that a constant or a parameter meets pays its top tiers for no work.
     - **It tests what the reward pays.** A trivial def that verifies reaches the 0.80 tier, and the 0.90 tier when its checked run is right on every held-out input, as `(return 0)`'s is on `lcm_int`. A trivial def the verifier can't prove earns no more than its parts do.
     - **It's a finite search, not a proof:** an `i64` answer of 2 that the spec doesn't mention passes it. Review covers what it misses.
     - **It needs no reference def,** so it runs whatever the other checks find, as they do. It runs on every task `gym/pool.py` checks, the 35 ports included, and their results are recorded.
  3. **Vericoding's next tasks, in order:**
     - **The candidates:** vericoding's Dafny tasks at the commit the harness imports from, 387cd69996792d452ead7b0460f36ee4c5cdd148. They're filtered as `gym/import_vericoding.py` filters them: one method, no QA issue, and only types B17-0 has. 952 of the 2,334 pass the filter.
     - **APPS, HumanEval and Verina first:** 435 of the 952 come from these three sources, and every one has a problem statement or names the problem it poses, which rule 1 needs. 32 of HumanEval's 78 have only a description generated from the spec, which begins `function_signature:` and then gives a stub such as "Process input." or "Sort elements.". Their intent is the HumanEval prompt that their source ID names, as rule 1 says, so DH0033's is HumanEval/34's. The build found this; the decision as accepted said every one has a statement. The other 517 come later. Only 161 of them have a statement: dafnybench's 314 have 130, and verified_cogen's 146 have none.
     - **Two more filters:** a task must be solved by at least one of the models vericoding ran on it, so a Dafny solution shows its spec can be met, and it can't be one of the harness's 28. That leaves 403.
     - **Hardest first:** the order is by the share of the models run on a task that solved it, lowest first. vericoding ran nine models on APPS's and HumanEval's tasks and eight on Verina's. Ties go to the shorter spec, counted in characters of its preamble, helpers and signature, and then to the ID. `gym/import_vericoding.py` writes the order, so it can be rerun.
     - **One task per problem:**
       - **A task is skipped** if it poses a test-set problem, a problem that a port in `gym/pool/` already poses, or one posed by a task earlier in the order.
       - **Same problem:** judged in review, as `split.json`'s table of problems is (D123), with each skip recorded in the write-up beside the task it repeats.
       - **For these tasks,** this replaces admitting a task that poses a test-set problem and holding it out. Existing ports that share a problem, such as `sort_seq_pred` and `sort_third`, keep their table entry.
     - **Batches of 50:** each batch is the first 50 tasks in order not yet taken or skipped, so a skip is replaced by the next task. Each batch is its own PR, with its write-up, as the first was.
     - **Each task's Dafny source** is written beside its port, as `gym/pool/vericoding/ID.dfy`, in the harness's task format, by the importer. The harness's 28 keep theirs in `gym/tasks/vericoding/`.
  4. **A port may bound an input's size where check 5 needs it.**
     - **When:** check 5 can't keep 25 inputs on which it decides every clause, because the reference's checked run on inputs the spec admits exceeds 20M steps or D59's call depth of 1000.
     - **The bound** is a `requires` on a measure of size the write-up names. The measure is n for one integer, and `(- r l)` for `segmenttree_build`'s range.
     - **Where it's set:** the write-up argues that the run's cost grows with the measure, with the other inputs at their worst. It records the reference's steps and call depth at the bound's edge, so the bound holds under any key, not only on the draws one key makes.
     - **How it's shown:** the header's failures state the bound, and the write-up lists it as a deviation from the source.
     - **The values proposed,** each measured so far only on one key's draws, so each is confirmed at its edge or lowered until it fits:
       - `trial_division_naive`: n at most 100,000;
       - `sieve_method`: n at most 500;
       - `counting_bits`: n at most 960. Its run costs about 22n² steps, which puts its edge near 950. Its spec also leaves element 0 free, which rule 1 strengthens;
       - `modp`: n at most 998.

       `segmenttree_build`'s is measured when its bound is added.
  - **Done when:**
    - `gym/pool.py` runs check 6, and `gym/test_pool.py` checks that it fails `lcm_int`'s spec as ported and passes its strengthened one;
    - the 35 ports' results and the pool's are recorded with check 6, and any task it changes is listed;
    - the first batch's 9 weak specs are strengthened, the five bounds added with their edges recorded, and `sieve_method`, `counting_bits` and `modp` added, with their entry checks recorded under the secret;
    - `gym/import_vericoding.py` lists the 403 in order and writes a batch's Dafny sources.

    The first batch of 50 follows in its own PR.
  - **As built (2026-12-02):**
    - **Rule 1:** 9 weak specs are strengthened, 8 from the first batch and `counting_bits`, each to the one answer, or the answers, its problem allows. `lcm_int` states the least common multiple through a posed `gcd`, which costs check 5 about Euclid's depth. `bubble_sort` stays as it is and out: its intent, a question about proving bubble sort's time complexity, doesn't say whether n counts swaps or comparisons, and check 6 fails it, since `(return 0)` verifies.
    - **Rule 4,** each edge measured on the reference's checked run:

      | Port | Measure | Worst of the other inputs | Edge | Bound | Steps at the bound |
      |---|---|---|---|---|---|
      | `trial_division_naive` | n | none; a prime n is worst | 250,006 | 100,000 | 7,999,178 at 99,991 |
      | `sieve_method` | n | none | 373 | 350, lowered from 500 | 16,970,731 |
      | `counting_bits` | n | none | 1,621 | 960 | 7,073,842 |
      | `modp` | n | none: steps don't depend on p | 998, by call depth | 998 | 32,288, depth 1,000 |
      | `segmenttree_build` | r − l | none: steps don't depend on l | 16,910 | 16,000 | 18,841,155 |

      `counting_bits`' rewritten reference costs about 7.7n² steps against the first one's 22n². Its bound stays at 960, the first one's edge, so a reply whose invariants cost as much still fits. `segmenttree_build`'s bound, as `(<= (- r l) 16000)`, doesn't narrow D88's draws, so every kept range has at most 10 keys.
    - **Check 6** passes on the 35 ports and on every pool port but `bubble_sort`.
    - **The pool** has 40 tasks from 50 ports, 33 to train on and 7 held out.
- **Why:**
  - **A weak spec pays for no work.** On `lcm_int`, `(return 0)` verifies, so a reply that returns 0 reaches the reward's 0.90 tier. Check 4 can't show it, since `mutants` changes one operator, literal, branch or statement of the reference at a time. Models find such answers: on 4 of the 9, the Dafny that verified in vericoding's own runs returns the trivial answer.
  - **Leaving weak specs out** loses about half of what's ported: 9 of the first batch's 17 ports.
  - **Admitting them with their survivors allowed** would train on specs that a trivial answer beats.
  - **Strengthening is D123's rule for FVAPPS,** and a pool spec is the task, so it needn't say what its source says (D123).
  - **Hardest first:** these are the tasks off-the-shelf models fail most, by the measure the importer already uses. Before any task is skipped, the first 50 come 23 from Verina, 19 from HumanEval and 8 from APPS, none solved by more than five ninths of the models run on it. Taking the shortest specs first would draw 44 of the first 50 from Verina, again before any skip, and the shortest Verina specs say as little as `SemiOrderedPermutation`'s, which is only `result >= 0`.
  - **A bound checked at its edge,** not on the draws: D88's draws change with the key, so a bound measured on one key's draws could fail on another's.
- **Alternatives:**
  - **Check 6 as more mutants:** a mutation that replaces the def's body with a trivial answer would let check 4 show `lcm_int`. But it would run only once a reference verifies, and would show a trivial answer only where it differs on the tests' inputs. A def that only calls a helper, as `lca`'s does, would then pass check 4's "at least one mutant" with none of its own code tested. And the mutant counts D121's workbench reports would change.
  - **A higher step limit, or checked runs that skip loop invariants,** in place of bounds:
    - 20M steps is the reward's limit, paid on every reply (D123);
    - a reply's invariants cost what the reference's do;
    - `modp`'s depth is in its `ensures`.
  - **Vericoding's other sources first:** most of their tasks have no statement to strengthen from.
- **Cost:**
  - **Ports say more than their sources,** and each addition needs review against the intent.
  - **Check 6 verifies up to 1,024 defs a task,** each with a body of one `return`. When D127 was written, tasks needed at most 126, and as built at most 216.
  - **Tasks a trivial answer meets are out,** even where the intent allows it.
  - **Five specs narrow their inputs** below what their sources admit.
- **Touches:** D31; D59; D88; D121; D123; WP11; `gym/pool.py`, `gym/test_pool.py`, `gym/import_vericoding.py`; `gym/pool/`, `gym/pool.jsonl`, `gym/pool-ports.jsonl`; ACTIVITY.md's first vericoding batch; README; the roadmap.

## D128 · D31's model trains on the pool's problems, posed in Dafny as their ports pose them, for D123's reward · Accepted (amends D123)
- **Date:** 2026-12-29
- **Decision:** D123 left out a reward for D31's model trained on Dafny, since the harness's Dafny verdicts give only the parse, check and verified tiers. This gives that model its tasks, its reward and the checks a task passes to enter its pool, so that the two models train on the same problems for the same reward.
  - **The same tasks, in pairs:** each task in D123's pool gets a Dafny task, and the pairs are frozen in a manifest with the port's ID and its place in the split. So the held-out slice and the gate's test set are held out from both models. A pair is in both pools or neither: if a Dafny task fails an entry check, its port leaves the B17 model's training set too, and the write-up records what that does to the split and to the tasks' difficulty. Today that's 175 pairs, 157 to train on and 18 held out.
  - **Each Dafny task says what its port says:**
    - **Its `requires` and `ensures`:** the port's clauses strengthened under D127's rule 1, its bounds under rule 4, its D60 ranges, and each function the source calls but doesn't define, defined as the port defines it. The source's Dafny spec stays beside the port, as D123 and D127 keep it.
    - **One `ensures` clause for each of the port's,** in the same order, so the two count the same parts.
    - **The port's domains:** an `i64` is a subset type of `int` over `i64`'s range, on parameters, sequence elements, data fields and results alike, and a vector's or slice's length is below 2^63, as B17's are. So a Dafny reply must show that its results are in range, as a B17 reply's types do. Inside, it may compute with `int`, and so needn't prove that its intermediate values fit, as a B17 reply must (D60). That's a difference between the languages, which the gate measures, not a difference in tasks.
    - **The port's operators:** B17's division and remainder truncate toward zero (D37), and Dafny's are Euclidean. So a clause that divides a value that may be negative does it through a function that truncates. Vectors become `seq`s, and slices, tuples and lengths keep the port's meaning.
    - **The port's ghost-fns stay ghost,** so a Dafny reply can't call them, as a B17 def can't (`E-GHOST-002`). `check_prime`'s spec is `res == is_prime(n)`, which a compiled `is_prime` would answer in one line.
    - **The port's parameter names,** so a held-out input passes to both by name.
  - **The reward is D123's table, with Dafny's verdicts:**

    | Tier | What Dafny shows | Reward |
    |---|---|---|
    | Parses | the reply and the task parse | 0.05 |
    | Checks | they resolve and type-check, with none of the harness's banned constructs or attributes, and no item without a body | 0.20 |
    | Some goals | 0.20, plus 0.30 times the share of parts proved, below | up to 0.50 |
    | Verified | no error under the canonical seed and 10 shuffled ones, as D23's goals are | 0.80 |
    | Right | verified, and right within the time limit on each of 25 held-out inputs | 0.90 |

    - **The weights stay the two rewards' shared placeholders,** tuned together when training starts. A reply that doesn't parse scores 0, as a B17 one does.
    - **The posed method's signature, `requires`, `modifies` and `ensures` are the task's:** the harness puts them in place of the reply's, as B17 adds a reply's def to the frozen module (D98). So the parts are the task's clauses, which the reply can't regroup or leave out. Its `decreases` is the reply's, which a recursive method may need.
    - **The harness's checks stand:** `assume`, `expect`, `decreases *` and `include` are banned, attributes outside its allow-list are too, and a method, function or lemma without a body is an axiom. Each fails the check tier, as `(assume false)` written as a call fails B17's tier 0. They're read as Dafny reads the reply, with block comments nested, and `dafny audit` must report nothing. Parsing and resolving are separate stages, where the harness now records both as `rejected`.
  - **Partial credit counts parts proved without resting on a failed goal,** as near to B17's closure (D80, D123) as Dafny allows. Dafny reports only the goals it can't prove, and proves a goal after a failed one by assuming the failed one.
    - **So the harness drops what fails, and verifies again.** Each round verifies under the canonical seed and 10 shuffled ones, with every error reported (`--error-limit 0`), and drops every failure of the 11 that it can drop.
    - **What it can drop** is ghost, so a drop never changes what the compiled code does. It replaces each item with `true`, or removes it, so no line moves:
      - a proof statement whose goal fails, its well-formedness included: an `assert` or `calc`, a `forall` statement with an `ensures` and no assignment, a call to a lemma or ghost method that binds no variable, and a ghost `:|`, whose variable then keeps its type but loses its condition;
      - a loop invariant that fails;
      - a helper's `ensures` clause that fails, and the helper's other `ensures` with it, as B17 withdraws all of a def's postconditions when one fails;
      - a task's `ensures` clause that fails, or that's ill-formed once an earlier one is dropped.
    - **A failure takes the class of the innermost proof statement, task clause or helper `ensures` it's in:** a function's precondition that fails inside an `assert` drops the `assert`.
    - **Everything else costs every part,** as a B17 clause needs every runtime goal proved (D123). That covers a failing precondition of a call to a compiled method or to a function, termination, well-formedness of compiled code, a frame, a compiled `:|`, a variable that may be uninitialized, a subset type's constraint, a result outside `i64`'s range included, conflicting assignments, a missing case, and running out of resource. The harness classifies each error by its message and by what it points at, and an error it can't classify costs every part too.
    - **After 5 rounds,** the harness drops every proof statement and loop invariant of the reply's that's left, and verifies once more.
    - **A part counts** when its clause is still there and the last round has no error at all. The reply's other goals together are one more part, which counts when nothing of the reply's was dropped.
    - **Where it differs from B17's closure,** as found so far:
      - a task clause that's ill-formed only once an earlier one is dropped fails, where B17 checks its spec's well-formedness as posed, so `counting_bits` returning `[0]` scores 0.275 against B17's 0.35;
      - a failure that costs every part costs them even in a helper the posed method never calls, where B17's closure withholds only the reply's extra part;
      - a recursive call still assumes the posed method's clauses that weren't dropped, where B17 withdraws them all at a recursive call once one fails, so an `abs` that recurses on x − 1 and returns 0 scores 0.40 against 0.30;
      - a function's body stays visible after its failed `ensures` is dropped, since Dafny's functions are transparent, so a function in the helper's place scores 0.30 against 0.20;
      - a reply that needs the fallback after 5 rounds may lose parts B17 would give.

      The build keeps a set of replies, each written in both languages for the same task, as a regression test, with each difference that remains recorded.
  - **Right on held-out inputs:**
    - **The inputs** are the B17 task's: D88's draws under the secret, seeded by its problem and the port's spec hash. So the two models' replies run on the same 25 inputs.
    - **The reference is the port's spec.** The reply is compiled, to a target the harness pins as it pins Dafny's version, and runs on each input. Its results convert to B17's values by the task's types. They're judged as a B17 reply's are: by the interpreter, with every `ensures` clause of the port's spec evaluated on them.
    - **Outcomes rank as `gym/reward.py` ranks B17's:** a wrong result or a runtime error on any input scores 0. Otherwise, an input that runs out of time, or whose clause the interpreter can't decide, keeps 0.80. Running out of stack is running out, as running out of depth is in B17, and a reply that runs out is rescored 0 if triage shows it never ends (D123). A verified reply that doesn't compile keeps 0.80 too. Each is recorded for triage.
    - **The limit is time, not steps,** since Dafny counts no steps. Each input gets a fixed number of seconds, set when the Dafny tasks are built. A compiled `:|` may choose any value that meets it, so a run is judged on the value the pinned compiler chooses.
    - **Each reward records what recomputing it needs,** as D123's do: the reply's hash, the port's spec hash and the Dafny task's, the inputs' hash, and the verifier: Dafny's version, the solver build, the seeds and the resource limit, all pinned, so that a run under another Dafny refuses to start. It also records the target, the machine and each input's time, since a rerun may differ on an input whose time was near the limit.
  - **A Dafny task enters D31's pool** when its port is in D123's pool and:
    1. it resolves, with none of the banned constructs, no item without a body, the port's domains and one `ensures` clause for each of the port's;
    2. a reference Dafny method verifies under the canonical seed and 10 shuffled ones: vericoding's or AlgoVeri's solution where it does, or one written with the task;
    3. compiled, the reference is right under the port's spec on each of the port's 25 held-out inputs, within a tenth of the time limit;
    4. **the two specs agree,** on the port's draws, both those its `requires` keep and those they reject, and on inputs drawn apart from D125's narrowing, with the values on either side of each bound:
       - each Dafny `requires` holds exactly when the port's does;
       - on each kept input, each Dafny `ensures` clause, evaluated alone, is true, false, undefined or undecided exactly when the port's clause in the same place is, for each output the port's checks give: its reference def's, its mutants' where they return one, and check 6's trivial defs'.

       A clause is undefined where it calls a function outside its `requires`. Dafny evaluates the clauses through compiled copies of the task's functions, made for this check alone, each checking its `requires` before it runs. The interpreter is extended to tell undefined from undecided, which `holds` doesn't yet. A clause that either side can't decide is reviewed instead, and the review recorded;
    5. no trivial answer verifies: check 6's defs (D127) written in Dafny, with any candidates Dafny's types add.
  - **Not in D128:**
    - the Dafny tasks themselves, which are written once it's accepted, as the pool's ports followed D123;
    - the base model, the compute, the prompts and the training. Whether the reward's own compute counts toward D31's "equal compute" is training's plan's to say;
    - the gate's test set. How it poses its Dafny tasks, and how D118's references judge Dafny replies, are the gate's to settle. M3's Dafny tasks differ from their B17 versions in places: `abs`'s doesn't exclude the least `i64`, as B17's does. And D118's audit reads B17's results: Dafny's `Partition` returns only `k` and changes its array in place, where the audit expects the array and `k`.
- **Why:**
  - **D31's comparison isolates the language** only if the problems, the specs and the reward are the same. D31's reason is that "a win could come from training alone rather than from the language", and a Dafny model trained on other problems, or on weaker specs, would differ in more than its language.
  - **The Dafny sources can't be posed as they are:**
    - **13 of the 175 tasks in the pool** have Dafny specs that don't resolve as posed, as `dafny resolve` shows: their preamble and signature call functions they don't define. vericoding's solution defines some of them, and 7 of the 13 resolve with it. Their ports define them from the statement, or replace them.
    - **39 of the 175 ports were strengthened** under rule 1: 9 when D127 was built, then 14, 7 and 9 in its three batches. So each of their sources is met by an answer its problem rules out, such as a cost of 0 for APPS 986's library, which vericoding's own solution returns. The Dafny model would reach the verified tier with such answers where the B17 model can't.
    - **36 were bounded** under rule 4, and 44 state D60 ranges with `in_i64`.
  - **The port's domains:** with `int` in place of `i64`, a Dafny reply could prove an answer the port rules out. `DV0069`'s spec admits an empty input, and asks only for a result of at least 0 there, so 2^63 meets it over `int`. It isn't an `i64`, though, so where an empty input is drawn the right tier would score the reply 0, with no hole in Dafny or its compiler.
  - **Pairs in a manifest:** the 175 tasks pose 173 problems, as `gym/split.json` names them, so dropping a task from one side alone would change what each model trains on.
  - **Dropping what fails, measured on Dafny 4.11:**
    - With `r := x`, the clauses `ensures r == x + 1` and `ensures r > x` get one error, on the first. The second is false, but goes unreported, since Dafny proves it by assuming the first.
    - A failing `assert r == x + 1` before `ensures r > x` hides the second the same way, and so do a failing `calc` step and a failing `ensures` of a lemma that's called.
    - `--isolate-assertions` doesn't help: it counts both second clauses as verified.
    - So partial credit taken from Dafny's error list would pay for an `assert false` first, as a share of goals did in D123's measurement. Dropped and verified again, both second clauses fail, as they should.
    - **Some failures can't be dropped, and hide what follows:** `var n: nat := -1` gets one error, and the false `ensures` after it none. Unless such an error costs every part, `r := 0` would earn all of `abs`'s parts.
    - **Only ghost code is dropped:** a `forall` statement can assign, as in `forall i | 0 <= i < 2 { a[0] := xs[i]; }`. Dafny reports its assignments as conflicting, and dropping the statement would score a program other than the reply.
    - **A helper's `ensures` together:** a helper returning 0 that promises a result of at least 0 and equal to 1 fails the second. Dropping only that one would leave the first for `abs` to rest on, a part B17's closure withholds.
    - **The fallback after 5 rounds:** 200 copies of `assert x == 1;` fail one a round, since each is proved by assuming the one before. Dropping them all at once leaves the clauses proved without them.
    - **Every seed in each round:** a goal that fails only under a shuffled seed would otherwise cost the verified tier but keep its part, where in B17 it's unproved.
  - **The task's contracts in place of the reply's:** a reply that restates the contracts itself, as the harness's replies do now, could regroup them. On `abs` with `r := 0`, restating both clauses scored 0.30, leaving out the one it can't prove 0.40, and joining the two with `&&` 0.20, where B17's `(return 0)` scores 0.40. Replacing the reply's `decreases` too would break a recursive method that counts up.
  - **Comments read as Dafny reads them:** the harness's lexer didn't nest block comments, so `/* /* */ // */ assume {:axiom} false;` passed its banned list and verified a false `ensures`. It's fixed, and `dafny audit` reports it as well. None of the 743 verified replies recorded has `assume`, `axiom` or a nested block comment.
  - **The port's spec as the reference:** both models are judged by the same clauses on the same inputs, and nothing is written per task beyond the Dafny task and its agreement check. If the two specs agree, a verified Dafny reply is wrong only through a hole in Dafny, its compiler or the interpreter, which is what the right tier is for (D123).
  - **The seeds:** D23 pays B17 only for a proof that holds under 11 seeds. `dafny verify` has no seed option of its own, but passes one to Boogie (`--boogie=/randomSeed:N`), and `dafny measure-complexity` verifies under n seeds (`--mutations`, `--random-seed`). So a proof that passes by one seed's luck is paid in neither model. M3's Dafny baseline verified under one run, and its verdicts stay as recorded.
  - **Compiling:** Dafny 4.11 here compiles to Python and Java, and each ran a loop of 10M additions in under half a second. Go needs `goimports` and C# the .NET SDK, and neither is installed.
- **Alternatives:**
  - **The Dafny sources as they are:** 13 don't resolve, and 39 say less than their ports, so the two models would train on different tasks.
  - **The sources, with the right tier judged by the port's spec:** a reply meeting a weak spec would reach 0.80, then score 0 for being wrong on held-out inputs. It would be paid less for meeting the spec it was given.
  - **`int` for `i64`:** a Dafny reply could then prove an answer that isn't an `i64`.
  - **The tasks' functions compiled, so entry check 4 can call them:** a reply could call them too, where B17's can't.
  - **Dafny's own tiers, with no partial credit:** simpler, but the two rewards would shape training differently, and the gate couldn't tell the language from the reward.
  - **Partial credit from Dafny's error list as it is:** pays for an `assert false` first.
  - **One verification per clause with the task's other clauses removed:** a clause can still rest on a failed `assert` of the reply's.
  - **Every Dafny error droppable:** a compiled `:|` or a subset type's constraint can't be dropped without changing what the code does, and hides the clauses after it.
  - **A count of steps for the right tier,** as B17's: Dafny has none. Compiling erases the ghost code and invariants that B17's checked run counts, so the two limits measure different work. The gate reports how many of each model's replies reach their limit.
  - **The reply's own `ensures`, compiled and run as the reference:** a clause with an unbounded quantifier doesn't compile.
  - **Other Dafny tasks for D31's model,** such as DafnyBench's or the rest of vericoding's: more of them, but not the problems the B17 model trains on.
- **Cost:**
  - **A Dafny task for each of the 175,** written and checked as a port is, and one for each task the pool gains.
  - **Partial credit needs up to 6 verifications, each under 11 seeds,** where B17's needs one under D23's seeds and the closure's rechecks. And it only approximates B17's, as listed above.
  - **The harness classifies Dafny's errors,** whose messages change as Dafny does, so its Dafny version stays pinned, and each class is tested.
  - **The right tier compiles each verified reply,** and its time limit isn't as exactly reproducible as a step count.
- **Touches:** D23; D31; D37; D60; D80; D88; D98; D118; D123; D125; D127; WP11; `gym/harness.py`, `gym/reward.py`; `gym/pool/`, `gym/split.json`; the roadmap; README.
