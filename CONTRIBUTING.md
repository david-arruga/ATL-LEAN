# Contributing

Reader documentation should explain the constructions, results and assumptions
provided by this repository. Keep its mathematical exposition self-contained
and its claims tied to its own declarations and evidence. Historical records
preserve their original context; current guides describe the current result.

Start with the [main results](docs/RESULTS.md) and [reading guide](docs/READING_GUIDE.md).
The repository currently requires authorized access. Submit focused pull requests
against `main`, describing the problem, the resulting change and the checks run.
Use a separate branch and preserve the existing history.

## Mathematical and implementation changes

State which definitions, hypotheses, theorem statements or executable operations
change. Preserve the distinction between semantic compilation, finite decision,
operation counters and measured runtime. If a change affects a claim or its
scope, explain that explicitly and update the corresponding documentation.
Proof placeholders, new assumptions introduced to close an obligation, and a
broader axiom allowlist are not substitutes for a proof.

Keep `lean-toolchain` and `lake-manifest.json` fixed unless the contribution is
specifically a reviewed dependency upgrade. Run the relevant commands in
[VERIFY.md](docs/VERIFY.md), normally including:

```bash
python3 -B scripts/verify_claims.py --scope all
```

The source-preservation checker currently compares every Lean file with the
recorded relocation baseline. A deliberate source change therefore requires an
explicit review of that preservation contract; do not silently disable the
check. The mathematical inspection declarations and axiom checks remain separate.

## Documentation changes

From the repository root, check local links and source references:

```bash
python3 -B scripts/check_reader_docs.py
```

Update the current guide for the affected result and add a concise changelog entry.
Keep dated records identifiable as historical; do not rewrite old pending states
as though the later result had already existed. Thesis section numbers must name
their edition. Software citation metadata must not invent a manuscript DOI,
release, affiliation or license.

Markdown and citation-only changes receive a documentation check without a Lean
rebuild. Changes to proof sources, build configuration, dependency pins, scripts
or workflow files also receive full Lean verification. A successful documentation
check establishes navigation and helper behavior, not theorem correctness.

## Helper changes and review evidence

Run the existing helper tests when changing their code or workflow use:

```bash
python3 -B -m unittest discover -s scripts -p 'test_*.py' -v
```

These tests exercise reporting, source-layout checks and document attachment;
they do not test the independent model-checking implementation in Python.
In the pull request, record the base/head commits, checks actually executed,
remaining limitations and the next step. Link Actions runs for their exact
checked revision. Never describe a queued run as a successful verification.

Repository naming, licensing, publication and manuscript distribution are
separate decisions. A documentation contribution does not authorize them.
