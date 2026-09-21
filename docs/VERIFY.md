# Verify the results on your own machine

[Home](../README.md) · [Read the mathematics](READING_GUIDE.md) · [Result inventory](RESULTS.md) · [Module map](PROJECT_MAP.md)

**Start with the ATL-to-ACG compilation theorem.** Checking it does not require running the finite model checker or understanding every cost module. These commands use `codex/lean-baseline`; historical `main` is not the snapshot described here.

## 1. Prerequisites and access

Install Git and **elan**, Lean's version manager, following the [official Lean installation guide](https://lean-lang.org/install/) or its [platform-specific manual](https://lean-lang.org/install/manual/). VS Code with the Lean 4 extension is useful for reading, but optional for command-line checks.

The repository is private at this release. Readers need permission from the owner and working Git authentication. A 404 or authentication failure is not a failed proof. Do not put access tokens in scripts or committed URLs.

The optional report launcher requires Python **3.10 or newer**, standard library only. It launches Lean and checks logs; it does not run the separate ATL-to-ACG Python implementation. Direct Lean commands work without the launcher.

Use a new checkout rather than resetting one containing your own edits. On Windows, use `python` or `py -3` if your installation does not expose `python3`. The Git and Lake commands remain the same. The automated workflow checks Linux; new native Windows/macOS runs are not claimed here.

## 2. Clone the correct branch and preserve versions

```bash
git clone --branch codex/lean-baseline https://github.com/david-arruga/ATL-LEAN.git
cd ATL-LEAN
git rev-parse HEAD
git status --short
lake env lean --version
lake exe cache get
```

Record the full commit: a branch can advance. To reproduce a recorded run, use its `report.json` commit in a separate clone with `git switch --detach FULL_COMMIT_SHA` before checking.

`lean-toolchain` selects **Lean 4.33.1**. `lakefile.toml` requests mathlib `v4.33.1`; `lake-manifest.json` pins it to `0df444a360eaa60ab8c11dca51a86af692955474` and pins the other dependencies. Elan obtains the selected toolchain when needed. The cache command obtains matching dependency artifacts.

**Do not run `lake update`, delete the manifest or select the newest Lean release to reproduce this result.** That changes the dependency snapshot. Network access and space for Lean/mathlib are required. Interrupted downloads or exhausted disk space are environment failures, not disproofs.

One downloaded `.lean` file is insufficient: imports and configuration are needed. A complete source ZIP supports the direct Lake commands, but the Git-based report launcher expects a checkout. Cloning is therefore preferred.

## 3. Verify the primary contribution

### Direct commands: no Python needed

```bash
lake build ATLExecutable
lake env lean Verification/Compilation.lean
```

The build follows the revised semantic compiler. The inspection prints the actual scope, contract, selected signatures and **12 axiom-dependency reports**. It does not import `Centraltheorem2`.

A typical line is

```text
'ATLCompilation.compile_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Subsets of these dependencies are permitted. Exact line numbers and total build-job counts are not the success criterion. Both commands must return successfully; read the statements as well as the dependency lines.

### Automated report

```bash
python3 scripts/verify_claims.py --scope compiler
```

This runs the targeted build and inspection. It requires all 12 expected reports exactly once and rejects every axiom outside the allowlist. Missing, duplicate or truncated reports fail, as do `sorryAx`, project-specific axioms and native-evaluation axioms. Success ends with

```text
CHECKED 12 selected declarations: no dependencies outside the allowlist.
```

Keep the printed evidence directory under `.lake/verification/`: `report.json`, `build.log`, `Compilation.log` and `lean-version.log`. The report records the actual commit, source hashes, toolchain, working-tree status, scope and dependencies. Local modifications are recorded, not disguised as the published snapshot.

## 4. Verify the additional finite decision and cost results

```bash
python3 scripts/verify_claims.py --scope all
```

This runs the existing full default build and checks both reader files: 12 compilation declarations plus 5 finite-decision/cost declarations. Success ends with

```text
CHECKED 17 selected declarations: no dependencies outside the allowlist.
```

The direct equivalent is

```bash
lake build
lake env lean Verification/Compilation.lean
lake env lean Verification/FiniteDecision.lean
```

The default build retains historical targets, including `Centraltheorem2`, and can emit historical warnings. A successful default build is **not** a certificate that every historical declaration is complete or free of additional axioms. The selected-declaration audit answers a narrower, explicit question.

For small executable regressions as well as signature inspection:

```bash
lake build ACGFiniteInputDecisionRegression
lake env lean ACGFiniteInputDecisionRegression.lean
```

These concrete cases supplement the universal theorems; they are not the primary evidence for correctness of the compiler.

## 5. What success means mathematically

**Build:** Lean elaborates definitions and proof terms for the requested targets and checks them against their types. Up-to-date compiled dependencies may be reused.

**Axiom dependencies:** `#print axioms` reports transitive dependencies of each declaration. The allowlist contains `propext` (propositional extensionality), `Classical.choice` (classical choice) and `Quot.sound` (quotient soundness). The checker fails instead of presenting a placeholder as evidence. See the Lean community's [advice on checking claimed proofs](https://github.com/leanprover-community/leanprover-community.github.io/blob/lean4/templates/did_you_prove_it.md).

**Meaning:** a human still needs to inspect whether the formal definitions and assumptions express the intended mathematics. A theorem's name is not its statement. The primary theorem concerns compilation/acceptance; the finite decision theorem adds an algorithm under a finite-input contract. Neither certifies Python.

The launcher is a coverage/log checker, not another proof kernel. Its unit tests check handling of good and defective logs, not ATL semantics.

## 6. Caches and trust

A fresh clone avoids silently reusing this project's old local build products. `lake exe cache get` still deliberately uses compiled dependency artifacts. Existing checkouts and CI can reuse project artifacts too. `Replayed` does not mean that module was freshly rebuilt from source.

These commands are not a clean reconstruction of every mathlib dependency or a run of an independent kernel implementation. Their trust boundary includes the pinned Lean toolchain and the compiled artifacts reused. A no-cache, all-dependencies rebuild needs a separate environment and an explicitly recorded procedure; it is not claimed by this release's CI evidence. Do not destructively reset your development tree to obtain a stronger-looking check.

## 7. Read in an editor or browser environment

Open the repository folder in VS Code, not an isolated file. With the Lean 4 extension, open `Verification/Compilation.lean` and inspect the printed contracts. Follow source links from [RESULTS.md](RESULTS.md) or go to a declaration's definition. The reading order is in [READING_GUIDE.md](READING_GUIDE.md).

A browser-hosted development environment can use the same branch and commands. It does not change the proof contract or grant private-repository access. No new cloud service or public deployment is required by this release.

## 8. Troubleshoot without changing the mathematics

| Symptom | Check first |
|---|---|
| `lake` not found | Finish elan installation, reopen the terminal and check PATH. |
| Wrong Lean version | Run inside this checkout with its `lean-toolchain`; do not rewrite it. |
| Missing imported object file | Build the documented target first and check dependency download. |
| Authentication/404 | Verify account permission and branch. |
| Network, disk or process interruption | Resolve the environment problem; preserve the log and retry the same snapshot. |
| Missing report or unexpected axiom | Treat verification as failed. Inspect the statement and log; never expand the allowlist just to pass. |

## 9. Recorded evidence

CI exercises both routes and preserves reports in a private Actions artifact for seven days. Save a local copy for longer retention. The [reader-release record](CHECKPOINT_2026_09_21_READER_GUIDE.md) identifies the exact check, revision and limits.

The original theorem/cost snapshot `1aa6f31bb55bdcdb6224fefbabd8c048b3fa73e8` predates the new helpers. To reproduce that older snapshot, build and inspect its original source files; do not expect `Verification/` to exist there.

As a presentation reference, the [PFR repository](https://github.com/teorth/pfr) puts a mathematical statement, reading paths and build instructions before development history. Its results and code are not dependencies or evidence for ATL-LEAN.
