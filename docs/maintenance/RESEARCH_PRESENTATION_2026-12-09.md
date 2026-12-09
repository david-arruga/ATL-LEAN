# Research presentation checkpoint — 9 December 2026

[Project](../../README.md) · [Documentation](../README.md) · [Changelog](../../CHANGELOG.md)

## Starting point and scope

The starting main is `38522f90a0b2c1115db61d56809e2e57ec133aeb`, with all 74 Lean
files already organized under `Lean/` and verified by run `35610397212`.
The next task is to finish the repository's presentation for a research reader.
This is not a new mathematical development or a repeat of the proof audit.

The companion PATH2 presentation is already integrated at
`52b691841dd04390642cfa394936a39ca709f9ba`, with successful main run `48310918367`.
Its dependency remains pinned to the starting PATH1 revision above. A new PATH1
documentation commit does not require changing that dependency.

## Changes prepared

- Result-focused entry points, documentation index, citation and contribution files.
- Fixed-revision reproduction and an observed verification evidence record.
- Explicit historical status for thesis v0.30 and its existing numbered references.
- Separate lightweight documentation checks and full Lean verification. Full checks
  remain required when source/configuration/scripts/workflows change; Markdown and
  citation-only changes use the documentation workflow.
- Full checks on pull requests into main and qualifying main pushes, without an
  additional full check on every push to the review branch.

All Lean files, theorem contracts, proof terms, counters, dependency pins, active
targets, inspection files and the mathematical checking launcher are preserved.
The historical PDF manifest and attachment helper remain unchanged. The two
manual release/dependency-update workflows are not invoked or modified.

## Validation and continuation

Check reader links, existing helper tests, citation metadata and workflow syntax.
Compare every Lean source and the pinned build/checking files with the starting
Git blobs. Because this block also changes CI configuration, inspect one full
pull-request verification run before proposing integration. That run exercises
the preserved source-layout check and both mathematical inspection routes.

Record executed checks, head/base identities, run URLs and any limitations in the
associated pull request. This dated preparation note does not predict success or
claim that the branch has already merged. A later interruption should resume from
that pull request's current state instead of repeating this preparation.

Integration into main requires the owner's specific authorization under the
project instructions. Keep the work on its review branch until then. Repository
names, licensing, visibility and publication remain separate decisions. The
manuscripts and independent Python model checker are outside this block.
