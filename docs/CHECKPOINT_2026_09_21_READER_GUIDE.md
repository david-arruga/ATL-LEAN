# Reader-facing release — 21 September 2026

## Purpose and baseline

This block closes presentation/reproducibility work for the **original** research stage. The priority is formal correctness of ATL-to-ACG compilation, especially its soundness/completeness theorem and the executable representation correspondence. No optimized O(NT) route is developed or claimed.

Repository: `david-arruga/ATL-LEAN`; branch: `codex/lean-baseline`.
Baseline before this block: `c429d2f7cc7a29afddf491bde60eac837bd2f0b5`.
Mathematical proof/cost snapshot used by thesis v0.30: `1aa6f31bb55bdcdb6224fefbabd8c048b3fa73e8`.
`main` remains at `2fb903229edc2ffba8e0e3b33d9468c08a2150bb`.

## What changed

The README now begins with the ATL-to-ACG theorem, its meaning and its hypotheses. Finite model checking and counter bounds are presented as additional results. It no longer requires a new reader to work through our chronology before finding the contribution.

The new [reading guide](READING_GUIDE.md) explains CGSs, ATL, strategies, ACG runs, soundness and completeness, with an illustrative example and links to actual declarations. [RESULTS.md](RESULTS.md) records separate semantic, executable, size and cost claims. [VERIFY.md](VERIFY.md) gives clone/build/inspection commands, the dependency pins, expected output, trust boundaries and troubleshooting. [PROJECT_MAP.md](PROJECT_MAP.md) groups modules by role and indexes the retained historical checkpoints.

`Verification/Compilation.lean` inspects existing declarations for the central contribution; `Verification/FiniteDecision.lean` separately inspects the finite decision and cost extension. They add no theorem assumptions, replacement proofs, algorithms or axioms.

`scripts/verify_claims.py` runs the documented build and inspection commands, rejects missing/duplicate axiom reports and dependencies outside the exact allowlist, and records the commit, source hashes, working-tree status and logs. `scripts/test_verify_claims.py` tests the log checker. `scripts/check_reader_docs.py` checks local navigation targets and simple source/heading anchors. These Python scripts are build/documentation tooling, not changes to the separate Python model checker.

The existing CI workflow now exercises those reader routes. Existing permissions, branch visibility, dependency pins, `lakefile.toml`, mathematical root modules and main-only docgen policy are preserved. No proof modules were moved or renamed. Old source paths and Git history remain valid.

## Verification already inspected

Checking-tool snapshot: `1387fb73c1644f75eca35ffb7e6e12fb57180641`.
CI execution: `35581159996`; job: `106274116544`; result: `completed / success`.
The principal Lean Action build, eight checker unit tests, compiler route, full route and subsequent diagnostics all succeeded. Docgen was skipped.

The downloaded private artifact `lean-development-diagnostics` has ID `10629848976` and SHA-256 `35e8cb7f57656df3b7f0a1afdd79f55fbf379cf4d5ec6c71d87fcb062da0e79b`.
Its reports and the complete multiline declaration output were inspected:

| Route | Result | Selected axiom reports | Build log |
|---|---|---:|---|
| `--scope compiler` | passed | 12 | 740 build jobs |
| `--scope all` | passed | 17, including the same 12 | 1106 build jobs |

All selected dependencies are contained in `propext`, `Classical.choice`, `Quot.sound`. There are no `sorryAx`, custom or native-evaluation axioms in those reports. Counts are selected declarations, not all theorems in the repository; the two routes overlap and must not be added as 29 distinct results.

The printed `Correct` definition quantifies over models in scope and starting states; `InThesisScope` does not require finite S. The signatures of the executable bridges, symbolic table bounds and later decision certificates were printed, not merely inferred from their names.

Each report hashes 80 verification inputs in this snapshot (the tracked Lean files, configuration and launcher). The compiler run began with a clean working tree; the full run recorded the generated untracked `ci-diagnostics/` directory from the preceding check. The verification inputs did not change during either check. That generated output directory is not a modification of a proof.

The eight parser tests were also run locally. They test multiline success, missing/truncated evidence, duplicates, unrequested declarations, `sorryAx`, custom axioms and native axioms. Those tests are not proof checking or experiments on ATL models.

## Scope of reproduction

These are real CI runs on the configured Linux runner with cached artifacts. They are not a clean rebuild of all dependencies, a second implementation of Lean's kernel, or new native Windows/macOS installation tests. No local Lean installation was available in the conversation environment; local work inspected the artifact and tested the Python log parser. No external kernel verifier, `lake lint` or separate full-repository axiom audit was run.

A plain successful default build still includes historical targets. `Centraltheorem2.lean` contains legacy axioms and is not the proof of the revised compilation theorem. The advertised selected dependency reports are the relevant scoped checks. The title of a theorem or a green build cannot substitute for reviewing its formal statement.

The reader documents were added after the checking-tool snapshot above. The current workflow additionally checks their local links and preserves `reader-docs.json` with the exact document hashes. Consult the corresponding CI run/report for that navigation check; it does not prove the mathematical statements or validate external URLs.

## Presentation sources and limits

The organization was informed by the [PFR repository](https://github.com/teorth/pfr): mathematical claim first, then a reading route and build instructions. Official Lean [installation instructions](https://lean-lang.org/install/) and the community's [proof-checking guidance](https://github.com/leanprover-community/leanprover-community.github.io/blob/lean4/templates/did_you_prove_it.md) were consulted. No mathematical result, code dependency or novelty claim is imported from those presentation references.

No theorem, hypothesis or cost bound was weakened to obtain a more attractive README. The finite decision bound remains the existing abstract F; the compilation remains the primary contribution. No claim of first-ever ATL-to-ACG translation or optimality is added.

## Persistence and remaining distribution decisions

All guides and checking tools are committed on the development branch. Artifacts have seven-day GitHub retention; a downloaded copy of the verification ZIP was delivered in this conversation. Local log-analysis files are temporary aids and not additional formal proofs. This checkpoint is documentation, not an updated thesis MAIN.

Thesis v0.30 remains the separate 136-page PDF/LaTeX delivery, identified by [its record](CHECKPOINT_2026_09_19_THESIS_V030.md). Neither the thesis nor the independent Python repository was modified or uploaded here. No benchmark was run and no optimized algorithm was started.

The repository remains private and `main` remains the historical default branch. The direct development-branch URL is therefore the correct reader entry today. Merging to `main`, changing the default branch, changing access or publishing a release requires a separate decision. A repository-wide physical folder migration or a generated public documentation site is not part of this reader release.

Next within this original-stage closure: review the reader-facing presentation and, only if authorized, decide the final landing branch and distribution. The old README's next-step suggestion about Python evaluation is deferred; it is not the objective of this block.
