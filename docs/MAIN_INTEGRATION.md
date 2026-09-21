# Official main branch: original-stage consolidation

[Home](../README.md) · [Results](RESULTS.md) · [Verify](VERIFY.md) · [Module map](PROJECT_MAP.md)

## Reader entry and scope

The official entry is **https://github.com/david-arruga/ATL-LEAN**, using its default `main` branch. Clone normally: no development branch is needed to obtain the current proofs, examples, guides and checking scripts. The repository remains private and requires authorized access.

The primary result is the formally verified ATL-to-ACG compilation, with soundness and completeness. The finite decision algorithm and its explicit abstract counter bound remain additional results. This consolidation does not develop an optimized O(NT) algorithm, rewrite any proved theorem, or alter the mathematical scope.

## Preserved versions

| Snapshot | Commit |
|---|---|
| Historical main before integration | `2fb903229edc2ffba8e0e3b33d9468c08a2150bb` |
| Original proof/cost closure used in thesis v0.30 | `1aa6f31bb55bdcdb6224fefbabd8c048b3fa73e8` |
| Reader-ready development baseline | `272dca42d5b1b781bb01e5ba917e5d4f4b001ce6` |

Integration preserves the commit graph. There is no force push, history rewrite, new repository, or change of authorship. Past branch names inside dated checkpoints are provenance, not current clone instructions.

## Retired files, not discarded results

Two root modules and their Lake targets are removed from the active source tree:

| File | Why it is not part of the active delivery |
|---|---|
| `Centraltheorem2.lean` | Superseded axiomatic attempt; the proved compilation is in `ATLCompilation.lean` and `ATLExecutable.lean`. |
| `LTLtoAutomata.lean` | Auxiliary historical LTL development, not a dependency of the retained ATL result. |

Both remain in Git history. A reader can inspect them without restoring or compiling them:

```bash
git show 272dca42d5b1b781bb01e5ba917e5d4f4b001ce6:Centraltheorem2.lean
git show 272dca42d5b1b781bb01e5ba917e5d4f4b001ce6:LTLtoAutomata.lean
```

The first preparation (`a9dfadb13b30a2175c76ce3e90326dc98a3991a4`, CI `35590952125`) passed its checks with 74 retained Lean files byte-for-byte unchanged. Inspection of that complete source archive then identified four additional unused historical axiom declarations inside `ATL.lean`: `ag_unfold`, `au_unfold`, `neg_ag_unfold`, `neg_au_unfold`. A search of the retained sources found only their declarations and two explanatory comments, not proof uses. The selected axiom reports already excluded these dependencies.

The final cleanup removes those four declarations rather than retaining assumptions as active source. The other 73 Lean files, including `Verification/`, remain byte-for-byte unchanged. `ATL.lean` is checked against the exact SHA-256 of the reviewed deletion-only edit. Definitions, existing proof bodies, compiler/solver algorithms, theorem statements and the dependency allowlist are not weakened or replaced. New builds and reports must be read for this final version; the successful first preparation is not presented as verification of a later source edit. `HistoricalGameDisjoint.lean` remains active: its subject is history-dependent strategies, not obsolete project history. Source paths and theorem links remain stable. There is no broad physical migration of proof modules in this consolidation.

## What changes for reproduction

The README and current guides point to `main`. The default build excludes the two retired modules. The versions in `lean-toolchain` and `lake-manifest.json` are preserved.

The CI workflow runs on pushes and pull requests, including `main`. Lean Action sets up the pinned toolchain and dependency caches with its automatic build/test/lint disabled; the explicit reader commands below perform the builds. CI runs the checker tests and removes only this project's `.lake/build` in its disposable checkout. The compiler-first and complete reader routes subsequently rebuild the local project sources. Dependency artifacts may still be cached; this is not a clean rebuild of all mathlib or an independent-kernel audit.

Reports are retained in the private `lean-reference-verification` Actions artifact:

- `source-layout.json` compares retained Lean sources and target coverage against the baseline, permits only the exact reviewed `ATL.lean` cleanup, verifies the two whole-file deletions and checks unchanged dependency pins.
- `reader-docs.json` checks the local navigation of the current guides.
- `compiler/report.json` checks the 12 primary compilation declarations.
- `all/report.json` checks 17 declarations, including those same 12, with the same axiom allowlist.
- The build and declaration logs retain their command output; `commit.txt` identifies the actual checkout.
- `source.zip` contains the complete tracked source snapshot, not Git history or downloaded dependencies.

`source-layout.json` is a preservation check, not a proof checker. The success of compilation does not replace reading the formal statements. [VERIFY.md](VERIFY.md) explains the exact trust boundary. Actions artifacts have seven-day retention; preserve a downloaded copy for long-term evidence. Inspect the [workflow](../.github/workflows/lean_action_ci.yml) and the run associated with the exact commit rather than treating this page as a substitute for a successful run.

## No automatic publication

Main-branch integration must not publish a document or release merely because the toolchain differs from historical main. The proof workflow has read-only repository permissions and does not deploy Pages or run docgen. Release creation is manual-only. The existing dependency-update workflow remains manual. No publication, release, visibility change or permission grant is part of this consolidation.

The thesis v0.30 is still the separate [identified MAIN/PDF delivery](CHECKPOINT_2026_09_19_THESIS_V030.md). Neither those files nor the independent Python model checker are modified here. The current guides supersede historical instructions to select a development branch; the dated checkpoints themselves are preserved unchanged.
