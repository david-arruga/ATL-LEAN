# Repository map and reading order

[Home](../README.md) · [Mathematical guide](READING_GUIDE.md) · [Results](RESULTS.md) · [Verification](VERIFY.md)

## Start here, not at the longest file

```text
README.md                       purpose, primary theorem, first commands
  docs/READING_GUIDE.md          concepts, soundness/completeness, representations
  docs/RESULTS.md                exact declaration names, assumptions and limits
  docs/VERIFY.md                 clone/build/inspect, expected output and trust
  docs/PROJECT_MAP.md            this guide to the source and historical records
  docs/MAIN_INTEGRATION.md       official main, source preservation and retired files

Lean/                           all mathematical sources (72 library modules)
  ATLCompilation.lean           primary compilation correctness theorem
  ATLExecutable.lean            executable representation and compiler bounds
  ...                           complete list in MODULE_INDEX.md
  Verification/
    Compilation.lean              inspect the primary contribution (12 reports)
    FiniteDecision.lean            inspect the additional decision/cost results (5)
scripts/
  verify_claims.py               run checks, enforce coverage, save versioned logs
  test_verify_claims.py          test the log checker, not the mathematics
  check_reader_docs.py          validate local reader navigation
  check_source_layout.py        check preservation and active target coverage
```

The official `main` contains the active development. All project `.lean` files now live under `Lean/`; their contents and logical module names are unchanged by this move. [`MODULE_INDEX.md`](MODULE_INDEX.md) lists all 74 files and direct imports, not merely the representative modules below. The two retired modules and four unused axioms described in the historical integration record remain absent. `Lean/Verification/` contains inspection entry points, not alternate implementations. [Source-layout record](SOURCE_LAYOUT.md).

## Mathematical route: the central ATL-to-ACG theorem

| Order | Source | Role |
|---|---|---|
| 1 | [CGS.lean](../Lean/CGS.lean) | States, legal local/joint/coalition moves, transition outcomes and scope. |
| 2 | [ATL.lean](../Lean/ATL.lean) | Formula syntax, histories and satisfaction; strategy data is defined in CGS. |
| 3 | [Automata.lean](../Lean/Automata.lean), [Games.lean](../Lean/Games.lean), [ACG.lean](../Lean/ACG.lean) | Automata/game infrastructure, ACG runs and acceptance-game correspondence. |
| 4 | **[ATLCompilation.lean](../Lean/ATLCompilation.lean)** | **Normalization, explicit compilation, soundness, completeness and the semantic main theorems.** |
| 5 | **[ATLExecutable.lean](../Lean/ATLExecutable.lean)** | **Executable occurrence representation, two-way run correspondence, output size and symbolic-compilation counter.** |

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
| Transition supports | [ACGMinimalSupports](../Lean/ACGMinimalSupports.lean), [ACGExecutableTransition](../Lean/ACGExecutableTransition.lean) | Minimal supports and the compiled transition shapes. |
| Finite model and arena | [ACGFiniteMoves](../Lean/ACGFiniteMoves.lean), [ACGFiniteArena](../Lean/ACGFiniteArena.lean), [ACGFiniteEnumeration](../Lean/ACGFiniteEnumeration.lean), [ACGFiniteAdjacency](../Lean/ACGFiniteAdjacency.lean) | Legal moves, vertex enumeration, totality, owner/edge correspondence. |
| Strategy/acceptance transport | [ACGFiniteStrategyTransport](../Lean/ACGFiniteStrategyTransport.lean), [ACGFiniteAcceptTransport](../Lean/ACGFiniteAcceptTransport.lean), [ACGFiniteRejectWinning](../Lean/ACGFiniteRejectWinning.lean), [ACGFinitePipeline](../Lean/ACGFinitePipeline.lean) | How the finite solver-facing arena inherits the semantic interpretation. |
| Generic Büchi solver | [BuchiSolver](../Lean/BuchiSolver.lean), [BuchiSolverCorrectness](../Lean/BuchiSolverCorrectness.lean), [BuchiAttractorIndexed](../Lean/BuchiAttractorIndexed.lean), [BuchiSolverIndexed](../Lean/BuchiSolverIndexed.lean) | Attractors, elimination, indexed execution and winning regions. |
| Direct adjacency | [ACGFiniteDirectSuccessors](../Lean/ACGFiniteDirectSuccessors.lean), [ACGFiniteDirectAdjacency](../Lean/ACGFiniteDirectAdjacency.lean), [ACGFiniteDirectSolver](../Lean/ACGFiniteDirectSolver.lean) | An alternative row construction linked to the same game and answer. |
| Global construction and packing | [ACGFiniteGlobalRowsCost](../Lean/ACGFiniteGlobalRowsCost.lean), [ACGFiniteMetadataPacking](../Lean/ACGFiniteMetadataPacking.lean), [ACGFinitePackedArena](../Lean/ACGFinitePackedArena.lean) | Generated rows, indices, owners, Büchi mask and complete solver input. |
| Complete decision | [ACGFiniteProgramDecision](../Lean/ACGFiniteProgramDecision.lean), **[ACGFiniteInputDecision](../Lean/ACGFiniteInputDecision.lean)** | Actual composition and the answer/counter certificate. |
| Input-only cost bound | [ACGFiniteExplicitDecisionBound](../Lean/ACGFiniteExplicitDecisionBound.lean), [ACGFiniteDecisionPolynomialGrowth](../Lean/ACGFiniteDecisionPolynomialGrowth.lean) | Elimination of generated-object parameters and the fixed-CGS cubic corollary. |
| Concrete regressions | [ACGFiniteGlobalRowsRegression](../Lean/ACGFiniteGlobalRowsRegression.lean), [ACGFinitePackedArenaRegression](../Lean/ACGFinitePackedArenaRegression.lean), [ACGFiniteInputDecisionRegression](../Lean/ACGFiniteInputDecisionRegression.lean) | Small checked examples; not substitutes for universal proofs. |

Names ending in `Size`, `Volume`, `Cost` or `Bound` identify size estimates, counter instrumentation or inequalities. The distinction must be checked in the declaration: a vertex-count lemma alone is not a construction-time theorem. Some files are proof-only; others define the timed implementation and prove its value correspondence.

`HistoricalGameDisjoint.lean` is **active mathematical infrastructure** about history-dependent game strategies. Its name is not a reason to classify it as obsolete. Likewise, older intermediate lemmas can remain dependencies of later results even when their original pending notes are superseded.

## Historical and auxiliary material

`Centraltheorem2.lean` and `LTLtoAutomata.lean` are **not included in the active tree or default build**. The former was a superseded axiomatic attempt; the latter was auxiliary LTL material outside the current ATL result. The [integration record](MAIN_INTEGRATION.md) identifies recoverable pre-cleanup versions. Four unused historical unfolding axioms were also removed from `ATL.lean`. No Git history was rewritten. The source-preservation check and a rebuild without old project artifacts guard against removing a dependency or altering a retained proof.

[FORMALIZATION_STATUS.md](FORMALIZATION_STATUS.md) and [END_TO_END_CORRECTNESS_STATUS.md](END_TO_END_CORRECTNESS_STATUS.md) retain earlier results and development history. They are not independent current to-do lists; read later closures alongside them. References to old branches or retired modules in these dated records describe past snapshots, not current checkout instructions.

## Checkpoints: provenance rather than the front page

The current consolidation is described in [MAIN_INTEGRATION.md](MAIN_INTEGRATION.md). The [reader-release checkpoint](CHECKPOINT_2026_09_21_READER_GUIDE.md) and earlier milestones remain historical records:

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

Some older checkpoints say a later-completed stage is pending. That is historical context, not a reopened obligation. The correction from 870 to 1066 jobs in the structural-row checkpoint remains in place; build-job counts are not theorem counts.

## Build configuration and other deliverables

`lean-toolchain` chooses Lean, `lake-manifest.json` pins dependencies, and `lakefile.toml` defines build targets and the source directory `Lean/`. `import ATLCompilation` still means the module `ATLCompilation`, now located at `Lean/ATLCompilation.lean`; there is no new `Lean.ATLCompilation` namespace. [.github/workflows/lean_action_ci.yml](../.github/workflows/lean_action_ci.yml) runs automated checks on the current project, including main. It does not publish documentation. None of these files is a mathematical theorem.

The LaTeX/PDF thesis and independent Python implementation are separate artifacts. Their relationship and locations are identified in [RESULTS.md](RESULTS.md). A reference to a thesis file does not make that file available from this repository. Cloning Lean does not download the thesis or certify Python.
