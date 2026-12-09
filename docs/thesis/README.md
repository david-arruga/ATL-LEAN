# Historical thesis v0.30: edition identity and reading map

[Project](../../README.md) · [Conceptual tour](../READING_GUIDE.md) · [Formal results](../RESULTS.md) · [Verify the Lean proofs](../VERIFY.md)

**David Arruga. _Compilation from Alternating-Time Temporal Logic to Automata over Concurrent Game Structures_. Research revision v0.30, 19 September 2026. 136 PDF pages.**

This page preserves the identity and page map of an earlier research edition.
It does **not** identify the latest PATH1 or PATH2 manuscript. The conceptual
tour explicitly marks its numbered thesis references as belonging to this
edition; current formal claims are listed in [RESULTS.md](../RESULTS.md).

## Access and document identity

The reference PDF has been delivered separately. **Its attachment to this repository is still pending; this page is a reading map, not a PDF download.** No temporary conversation URL or link to a nonexistent repository PDF is used. Once the exact PDF is installed, it belongs at `docs/thesis/TESIS_REVISADA_v030.pdf`.

The source and PDF remain those of v0.30. This guide is not a new thesis revision, an amended proof, or a new institutional approval. The academic dates on the original title page and the date of this research revision have different meanings.

| Item | Identity |
|---|---|
| PDF filename | `TESIS_REVISADA_v030.pdf` |
| PDF size | 2,144,308 bytes |
| PDF pages | 136 |
| PDF SHA-256 | `027966c32dacac8e5b10d030d64a8de1622f20b8c897c3dadfe5f9458eef5352` |
| Main source filename in the LaTeX project | `MAIN_REVISADO.tex` |
| Same source delivered separately | `MAIN_REVISADO_v030.tex` |
| Source SHA-256 | `cc27af5c9f3b1a6e39f18f87a84b8e885e74d356e67b5aac061ce68b01f9aa78` |

[Manifest](MANIFEST.json) · [Original delivery record](../CHECKPOINT_2026_09_19_THESIS_V030.md)

The original delivery record remains historical: it states where the files were hosted when v0.30 was delivered. The active guide and this page identify the current access status. Neither the old `MAIN.tex` nor a historical Python-repository PDF should be substituted for this edition.

## Reading map

**Printed pages** are the numbers printed in the thesis. **PDF pages** count from the title page as page 1; the main text has a ten-page offset. Chapter and theorem numbers below refer specifically to v0.30. The PDF bookmarks also identify the major sections.

| What you want to understand | Thesis section | Printed pages | PDF pages |
|---|---|---:|---:|
| What the thesis sets out to establish | Chapter 1, introduction and goals | 1–4 | 11–14 |
| Systems with several agents and strategy semantics | §2.2, Open Systems; §2.2.1, ATL | 11–21 | 21–31 |
| What an ACG is and what its runs mean | §2.3.3, Automata over Concurrent Game Structures | 30–36 | 40–46 |
| Closure and normalized continuation obligations | Definition 3.2 in §3.3 | 47–48 | 57–58 |
| The direct ATL-to-ACG construction | §3.4, beginning with its input conventions | 50–54 | 60–64 |
| The transition rules and accepting states | Definition 3.3; Lemmas 3.11–3.13 | 51–54 | 61–64 |
| Indexed representation and its symbolic construction cost | Definition 3.4; Lemma 3.14; Proposition 3.15 | 54–56 | 64–66 |
| The written main compilation theorem | Theorem 3.16 | 57 | 67 |
| Why acceptance implies satisfaction | §3.4.1, Correctness I: Soundness | 61–65 | 71–75 |
| Why satisfaction yields acceptance | §3.4.2, Correctness II: Completeness | 66–71 | 76–81 |
| The written implementation and finite game presentation | Chapter 4 | 72–91 | 82–101 |
| Exact scope of the executable Lean result and its cost | Chapter 5, Lean Verification | 92–97 | 102–107 |
| Versioned Python evidence versus historical experiments | Chapter 6 | 98–108 | 108–118 |

The closure is introduced in the preceding tree-automaton section and explicitly reused by the ACG construction. Reading that definition does not mean that the ACG theorem assumes a fixed tree-direction encoding. Section 3.4 states its own CGS scope.

## Suggested reading paths

**Understand the central contribution:** read the [conceptual tour](../READING_GUIDE.md), then Definition 3.2, §3.4 and the two correctness subsections. The tour supplies the argument's structure; the thesis develops the mathematical cases.

**Inspect the formalization:** use [RESULTS.md](../RESULTS.md) to locate the corresponding declarations, then [Lean/Verification/Compilation.lean](../../Lean/Verification/Compilation.lean) and the [reproduction guide](../VERIFY.md). Chapter 5 explains why formula-labelled, occurrence-indexed and finite-game presentations must not be treated as identical records or identical cost models.

**Study the finite decision application:** continue to Chapter 4 and Chapter 5 only after the ATL-to-ACG statement is clear. The solver and complete counter are additional results, not the definition of the compilation theorem.

The current `main` includes later presentation and removal of unused historical axioms. It preserves the proved statements and proof bodies represented by v0.30, but is not the same commit as the one identified when the PDF was produced. [MAIN_INTEGRATION.md](../MAIN_INTEGRATION.md) records that transition.

## Installing the exact PDF in the repository

A maintainer with the separately delivered PDF can add it without changing the mathematical sources. From a complete local checkout, run:

```bash
python3 scripts/attach_thesis_pdf.py /path/to/TESIS_REVISADA_v030.pdf
```

The script checks the exact size and SHA-256, copies the PDF to the versioned path and enables its links on this page and in the main README. It refuses a different file or an unexpected documentation state, and does **not** commit, push, alter access permissions or modify Lean sources. Review the resulting diff before committing the PDF and the two Markdown files. Its local success is a document-identity check, not a Lean build.

The repository remains private. Adding the document here would not change that visibility. Do not enable a public download or publishing workflow as a substitute for attaching it to the authorized repository.
