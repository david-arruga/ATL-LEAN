# Source-directory consolidation — 21 September 2026

[Home](../README.md) · [Sources](../Lean/README.md) · [Module index](MODULE_INDEX.md) · [Verify](VERIFY.md)

## Scope

Baseline: `9da8f6e8683b32242651eb253c3bb13613259be1` (the conceptual-tour main).
This is a source-location and reader-navigation change for the original-stage
formalization, not a new algorithm, mathematical proof or optimization.
The primary result remains ATL-to-ACG compilation with soundness and completeness.

## Exact relocation

All 74 tracked `.lean` files move by the single rule
`old/path.lean -> Lean/old/path.lean`, **without changing their bytes**.
This includes 72 library modules formerly at the root and the two files formerly
under `Verification/`. No theorem, definition, import line, hypothesis, proof,
example or counter is edited. The package-level `srcDir = "Lean"` is the only
Lake configuration change. Library names, ordered default targets, Lean version
and dependency pins remain fixed. Thus `import CGS` and `import ATLCompilation`
continue to use the same logical names; no prefix is added to their namespaces.

The normal clone still uses `main`. The source tree at the repository root is
shorter; the guides and `Lean/README.md` explain where to start. `MODULE_INDEX.md`
lists every source module and its direct project imports, so representative
module tables are not mistaken for the full inventory.

## Checking the move

The source-layout helper compares all moved source bytes against the baseline,
checks that every local import resolves, verifies the 72 library targets and
two inspection entry points, and checks unchanged pins. It also requires the
proof-checking launcher to differ **only** in its two physical inspection paths.
The selected declarations and axiom allowlist therefore remain unchanged.

A small lexical scan ignores nested comments and ordinary strings and flags
`sorry`, `admit`, `axiom`, `sorryAx` or `native_decide` in project code. It is not
a full Lean parser or an audit of all declarations' semantic meaning. Its results
supplement the builds and the 12/17 transitive axiom reports, not replace them.
Unit tests cover the lexical scan and import inventory. The documentation checker
covers the current guides, new source landing page and exhaustive module index.

CI clears local project build products in the disposable runner before the
compiler-first and complete reader routes. The full route may reuse compiler
modules just rebuilt by the first route. Lean/mathlib dependency caches remain
permitted: this is not a clean rebuild of all dependencies or an independent
kernel audit. Final run IDs and artifact/commit checks are recorded in the
associated pull request after execution, not predicted by this document.

## Interpretation and continuity

For a focused mathematical question, use the conceptual guide, the result
inventory and then the precise declaration in `Lean/`. The materials are
self-contained as project source once the pinned external dependencies are
installed. Another assistant can be directed to these entry points, but no
repository layout guarantees that an AI will read all files or interpret a
formal statement correctly. Read definitions and hypotheses and run Lean.

Earlier checkpoints and thesis v0.30 retain the paths of their exact snapshots;
the path-mapping rule above locates their current counterpart. They are not new
instructions to switch branches. Git history is preserved, without a force push.
The recorded removal of obsolete axiomatic files remains in force; no old
construction is restored or silently assumed by this move.

The thesis PDF attachment remains the separately recorded distribution task.
No PDF/LaTeX revision, Python model-checker change, new public release, visibility
change or O(NT) work occurs here. All active project Lean sources are delivered;
this does not enlarge the stated claims to parsing, physical time, memory,
nonemptiness or ATL*.
