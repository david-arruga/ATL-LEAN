# Conceptual tour and thesis navigation — 21 September 2026

[Home](../README.md) · [Tour](READING_GUIDE.md) · [Thesis map](thesis/README.md) · [Formal results](RESULTS.md)

## Scope and baseline

This is a presentation/documentation block for the original verified ATL-to-ACG project. Baseline: `1493c9bb22054614b2e1a8b81008c6ff64d3084e`, the integrated main revision. The primary contribution remains the compilation theorem, including soundness and completeness. No O(NT) optimization or independent Python-model-checker development is part of this work.

## Changes

The README introduces the mathematical problem, the automaton construction and the primary theorem before presenting finite decision/cost extensions. The conceptual tour follows one illustrative until formula through the model, strategies, closure, transitions, run trees, Büchi and both correctness directions. It distinguishes positive/negative temporal cases, strategic response order, silent steps, closure labels versus occurrence indices, and semantic model scope versus the finite executable input contract.

Each section identifies relevant thesis sections and Lean definitions or theorem families. The proof-case names were checked against the baseline sources. The running example is an explanation derived from the definitions, not a newly verified regression or experimental result. Existing proof arguments are described, not replaced.

The thesis page supplies a version-specific reading map with printed and physical PDF page numbers and a machine-readable identity manifest. The v0.30 file was recovered and checked: 136 pages, 2,144,308 bytes, SHA-256 `027966c32dacac8e5b10d030d64a8de1622f20b8c897c3dadfe5f9458eef5352`. The main-source hash agrees with the original delivery record. The document recovery status was consulted before interpreting the historical v0.29 labels. The table of contents and construction pages were inspected. The PDF and MAIN bytes are unchanged; no LaTeX build was performed.

## PDF attachment status

The exact PDF is available in the conversation but **is not yet stored in this repository**. The connected text-editing operations and available local Git environment did not provide a practical local-file upload route; the local Git network attempt failed at DNS resolution. No temporary conversation download URL, fake PDF, substitute historical document or broken PDF link was inserted. The top-level thesis link leads to a page that states this status explicitly.

`scripts/attach_thesis_pdf.py` completes this one remaining distribution step from a maintainer's local checkout. It validates the recorded PDF bytes/hash, copies the exact file and enables the two reader links. It validates the plan before writing and does not commit, push, modify Lean files or change visibility. Its six tests use synthetic fixtures; a separate disposable local test used the actual v0.30 PDF. Neither kind of test is proof checking. Repository attachment must be recorded separately once it actually occurs.

## Preservation and validation

All 74 retained Lean source/inspection files, `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` and `scripts/verify_claims.py` are preserved byte for byte relative to the baseline. No theorem, hypothesis, definition, algorithm, allowed axiom or cost budget is changed. The existing result inventory, module map and reproduction commands remain unchanged. Historical checkpoints remain historical; this record does not overwrite their claims.

The navigation checker includes the new tour record and thesis page. The CI workflow additionally runs the thesis-attachment tests; all existing source-preservation and compiler/full verification steps are retained, including clearing only project build products in the disposable CI checkout. Dependency caches remain permitted. The workflow still has read-only repository permissions and does not publish Pages or releases.

Local navigation/test results concern the proposed documentation snapshot. A final CI run and any main merge have their own commit IDs and reports; consult the associated pull request/Actions record for their observed outcomes. This file deliberately does not predict a future successful run. Tests of documentation tooling, visual review and file hashes do not replace Lean's kernel or semantic review of the formalization.

## Continuity

The current main entry remains the reader's destination once the documentation is integrated; the temporary preparation branch is not an extra dependency for users. The next pending distribution task is attaching the exact PDF, not proving the compiler again. Thesis v0.30, its separate LaTeX project, repository privacy and the independent Python implementation are unchanged. No new scientific novelty or optimality claim is introduced by this guide.
