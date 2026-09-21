# Repository map and reading order

[Home](../README.md) · [Mathematical guide](READING_GUIDE.md) · [Results](RESULTS.md) · [Verification](VERIFY.md)

## Start here, not at the longest file

```text
README.md                       purpose, primary theorem, first commands
  docs/READING_GUIDE.md          concepts, soundness/completeness, representations
  docs/RESULTS.md                exact declaration names, assumptions and limits
  docs/VERIFY.md                 clone/build/inspect, expected output and trust
  docs/PROJECT_MAP.md            this guide to the source and historical records

Verification/
  Compilation.lean              inspect the primary contribution (12 reports)
  FiniteDecision.lean            inspect the additional decision/cost results (5)
scripts/
  verify_claims.py               run checks, enforce coverage, save versioned logs
  test_verify_claims.py          test the log checker, not the mathematics
```

The mathematical `.lean` modules retain their original root paths. This reader release adds organization and navigation **without moving proofs, breaking old imports or rewriting history**. A physical module migration would be a separate, regression-checked change. `Verification/` contains inspection entry points, not alternate implementations.

## Mathematical route: the central ATL-to-ACG theorem

| Order | Source | Role |
|---|---|---|
| 1 | [CGS.lean](../CGS.lean) | States, legal local/joint/coalition moves, transition outcomes and scope. |
| 2 | [ATL.lean](../ATL.lean) | Formula syntax, strategies, histories and satisfaction. |
| 3 | [Automata.lean](../Automata.lean), [Games.lean](../Games.lean), [ACG.lean](../ACG.lean) | Automata/game infrastructure, ACG runs and acceptance-game correspondence. |
| 4 | **[ATLCompilation.lean](../ATLCompilation.lean)** | **Normalization, explicit compilation, soundness, completeness and the semantic main theorems.** |
| 5 | **[ATLExecutable.lean](../ATLExecutable.lean)** | **Executable occurrence representation, two-way run correspondence, output size and symbolic-compilation counter.** |

The central stopping point is `ATLCompilation.compile_correct` / `compile_accepts_iff`, followed by `formula_compile_run_correct` and the executable bridges. The later finite solver is not needed to define the semantic contribution.

A conceptual dependency picture (not an exhaustive import graph) is:

```text
CGS and ATL semantics -- ACG runs and acceptance games
                         |
                         v
           ATLCompilation: φ -> Aφ, soundness/completeness
                         |
                         v
           ATLExecutable: representation correspondence
                         |
                         v
           finite arena -> finite solver -> answer and counter
```

## Additional route: decision on an explicitly finite model

| Group | Representative modules | What to look for |
|---|---|---|
| Transition supports | [ACGMinimalSupports](../ACGMinimalSupports.lean), [ACGExecutableTransition](../ACGExecutableTransition.lean) | Minimal supports and the compiled transition shapes. |
| Finite model and arena | [ACGFiniteMoves](../ACGFiniteMoves.lean), [ACGFiniteArena](../ACGFiniteArena.lean), [ACGFiniteEnumeration](../ACGFiniteEnumeration.lean), [ACGFiniteAdjacency](../ACGFiniteAdjacency.lean) | Legal moves, vertex enumeration, totality, owner/edge correspondence. |
| Strategy/acceptance transport | [ACGFiniteStrategyTransport](../ACGFiniteStrategyTransport.lean), [ACGFiniteAcceptTransport](../ACGFiniteAcceptTransport.lean), [ACGFiniteRejectWinning](../ACGFiniteRejectWinning.lean), [ACGFinitePipeline](../ACGFinitePipeline.lean) | How the finite solver-facing arena inherits the semantic interpretation. |
| Generic Büchi solver | [BuchiSolver](../BuchiSolver.lean), [BuchiSolverCorrectness](../BuchiSolverCorrectness.lean), [BuchiAttractorIndexed](../BuchiAttractorIndexed.lean), [BuchiSolverIndexed](../BuchiSolverIndexed.lean) | Attractors, elimination, indexed execution and winning regions. |
| Direct adjacency | [ACGFiniteDirectSuccessors](../ACGFiniteDirectSuccessors.lean), [ACGFiniteDirectAdjacency](../ACGFiniteDirectAdjacency.lean), [ACGFiniteDirectSolver](../ACGFiniteDirectSolver.lean) | An alternative row construction linked to the same game and answer. |
| Global construction and packing | [ACGFiniteGlobalRowsCost](../ACGFiniteGlobalRowsCost.lean), [ACGFiniteMetadataPacking](../ACGFiniteMetadataPacking.lean), [ACGFinitePackedArena](../ACGFinitePackedArena.lean) | Generated rows, indices, owners, Büchi mask and complete solver input. |
| Complete decision | [ACGFiniteProgramDecision](../ACGFiniteProgramDecision.lean), **[ACGFiniteInputDecision](../ACGFiniteInputDecision.lean)** | Actual composition and the answer/counter certificate. |
| Input-only cost bound | [ACGFiniteExplicitDecisionBound](../ACGFiniteExplicitDecisionBound.lean), [ACGFiniteDecisionPolynomialGrowth](../ACGFiniteDecisionPolynomialGrowth.lean) | Elimination of generated-object parameters and the fixed-CGS cubic corollary. |
| Concrete regressions | [ACGFiniteGlobalRowsRegression](../ACGFiniteGlobalRowsRegression.lean), [ACGFinitePackedArenaRegression](../ACGFinitePackedArenaRegression.lean), [ACGFiniteInputDecisionRegression](../ACGFiniteInputDecisionRegression.lean) | Small checked examples; not substitutes for universal proofs. |

Names ending in `Size`, `Volume`, `Cost` or `Bound` identify size estimates, counter instrumentation or inequalities. The distinction must be checked in the declaration: a vertex-count lemma alone is not a construction-time theorem. Some files are proof-only; others define the timed implementation and prove its value correspondence.

`HistoricalGameDisjoint.lean` is **active mathematical infrastructure** about history-dependent game strategies. Its name is not a reason to classify it as obsolete. Likewise, older intermediate lemmas can remain dependencies of later results even when their original pending notes are superseded.

## Historical and auxiliary material

[`Centraltheorem2.lean`](../Centraltheorem2.lean) contains legacy axioms and is not the source of the revised main compilation result. It is retained in the historical default build. The reader-facing compilation target instead follows `ATLExecutable -> ATLCompilation -> ACG`. The selected axiom checks verify what those advertised theorems actually depend on.

[`LTLtoAutomata.lean`](../LTLtoAutomata.lean) is auxiliary material, not the main ATL compilation entry point. Do not infer a universal verification claim for every historical/auxiliary declaration from `lake build` succeeding.

[`docs/FORMALIZATION_STATUS.md`](FORMALIZATION_STATUS.md) and [`docs/END_TO_END_CORRECTNESS_STATUS.md`](END_TO_END_CORRECTNESS_STATUS.md) retain earlier results and development history. They are not independent current to-do lists; read later closures alongside them. The reader release changes navigation, not the validity of the existing proofs.

## Checkpoints: provenance rather than the front page

The latest reader-release record is [CHECKPOINT_2026_09_21_READER_GUIDE.md](CHECKPOINT_2026_09_21_READER_GUIDE.md). Earlier milestones remain available:

| Milestone | Record |
|---|---|
| Thesis v0.30 delivered separately | [19 September: MAIN/PDF delivery](CHECKPOINT_2026_09_19_THESIS_V030.md) |
| Explicit input-only polynomial | [Polynomial bound](CHECKPOINT_2026_09_18_EXPLICIT_POLYNOMIAL_COST.md) |
| Complete coded decision | [Full decision](CHECKPOINT_2026_09_18_FULL_DECISION_COST.md) |
| Packaged solver input | [Packing](CHECKPOINT_2026_09_18_PACKED_ARENA_COST.md) |
| Global vertices and rows | [Global preparation](CHECKPOINT_2026_09_18_GLOBAL_PREPARATION_COST.md) |
| Local support/atom preparation | [Local preparation](CHECKPOINT_2026_09_18_LOCAL_PREPARATION_COST.md) |
| Structural row generation | [Rows](CHECKPOINT_2026_09_18_STRUCTURAL_ROWS_COST.md) |
| Direct arena/indexing | [Direct route](CHECKPOINT_2026_09_18_DIRECT_INDEX_COST.md) |
| Timed solver certificate | [Solver certificate](CHECKPOINT_2026_09_18_TIMED_CERTIFICATE.md) |

Some older checkpoints say a later-completed stage is pending. That is historical context, not a reopened obligation. The recorded correction from 870 to 1066 jobs in the structural-row checkpoint remains in place; build-job counts are not theorem counts.

## Build configuration and other deliverables

`lean-toolchain` chooses Lean, `lake-manifest.json` pins dependencies, and `lakefile.toml` defines build targets. `.github/workflows/lean_action_ci.yml` runs automated checks. None of these files is a mathematical theorem.

The LaTeX/PDF thesis and independent Python implementation are separate artifacts. Their relationship and locations are identified in [RESULTS.md](RESULTS.md). A source reference to a thesis file does not make that file available from this repository. Do not expect cloning Lean to download the thesis or certify Python.
