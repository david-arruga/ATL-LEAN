# Changelog

This file records reader-facing changes. Exact source revisions and verification
evidence are kept in the linked records and pull requests.

## Unreleased — research documentation

- Focus current reader guides on this repository's own constructions and formal
  guarantees; retain the historical manuscript identity and verification scope.

- Add a documentation index, software citation metadata and contribution guide.
- Separate current formal results from the historical thesis v0.30 page map.
- Use fixed-revision reproduction commands and an explicit verification record.
- Separate documentation checks from full Lean checks; avoid a second full run
  for pushes to a review branch that is already checked through its pull request.
- Preserve all 74 Lean files, their statements/proofs, dependency pins and the
  existing verification allowlist and 12/17 selected-declaration inventories.

Preparation and continuation are recorded in
[the maintenance note](docs/maintenance/RESEARCH_PRESENTATION_2026-12-09.md).
This entry is not a new mathematical release or a manuscript revision.

## Verified source baseline

Commit `38522f90a0b2c1115db61d56809e2e57ec133aeb` places all active project Lean
sources under `Lean/`, preserving their logical module names. Its full check is
[run 35610397212](https://github.com/david-arruga/ATL-LEAN/actions/runs/35610397212).
See the [source-layout record](docs/SOURCE_LAYOUT.md) for the original change and
the [verification record](docs/verification/2026-12-09.md) for its evidence.
