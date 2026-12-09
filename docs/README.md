# Documentation

[Project](../README.md) · [Reading guide](READING_GUIDE.md) · [Results](RESULTS.md) · [Verify](VERIFY.md)

## Current reader guides

| Question | Document |
| --- | --- |
| How does the ATL-to-ACG construction work? | [Conceptual tour](READING_GUIDE.md) |
| What is proved, with which assumptions and cost model? | [Results and formal contracts](RESULTS.md) |
| How can I reproduce the verification? | [Verification instructions](VERIFY.md) |
| Which modules should I read first? | [Repository map](PROJECT_MAP.md) |
| Where is every module, and what does it import? | [Complete module index](MODULE_INDEX.md) |
| What is the recorded verification evidence? | [Source-baseline evidence](verification/2026-12-09.md) |
| How should I cite or contribute to this software? | [Citation metadata](../CITATION.cff) and [contribution guide](../CONTRIBUTING.md) |

The formal claims are determined by the Lean definitions and theorem statements.
The conceptual tour explains their mathematical role; the result inventory makes
their scope explicit. The indexed written analysis and the expanded Lean
implementation have distinct counter contracts.

## Manuscript editions

[Thesis v0.30](thesis/README.md) is a **historical** 136-page edition, identified by
its manifest and page map. It does not identify a later edition of the thesis,
and its PDF is not currently included in this repository. Numbered thesis references
in the conceptual tour explicitly belong to that edition. Later manuscripts
are independently versioned and distributed; neither cloning this repository
nor reading an old page map retrieves them.

## Historical records and provenance

[Original main integration](MAIN_INTEGRATION.md), [source relocation](SOURCE_LAYOUT.md),
[the conceptual-tour record](CONCEPTUAL_TOUR_RECORD.md) and the dated
`CHECKPOINT_*` documents explain earlier snapshots. The
[checkpoint table](PROJECT_MAP.md#checkpoints-provenance-rather-than-the-front-page)
links their principal milestones. Early status files can retain obligations that
were closed later; they are not current task lists.

These records keep the paths, branch names and manuscript numbering of their
own versions. Current reproduction commands are in [VERIFY.md](VERIFY.md).
The [presentation maintenance note](maintenance/RESEARCH_PRESENTATION_2026-12-09.md)
records this documentation block; its associated pull request carries the final
commit and run identities after checks complete.
