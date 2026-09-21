# Verify the results on your own machine

[Home](../README.md) · [Read the mathematics](READING_GUIDE.md) · [Result inventory](RESULTS.md) · [Module map](PROJECT_MAP.md)

**Start with the ATL-to-ACG compilation theorem.** It does not require running the finite model checker or understanding every cost module. The commands below use the existing development branch; `main` is historical and is not the snapshot described by these guides.

## 1. Prerequisites and access

Install Git and Lean's version manager **elan**, following the [official Lean installation guide](https://lean-lang.org/install/). VS Code with the Lean 4 extension is useful for reading proofs, but is not required for command-line checking. The [manual installation guide](https://lean-lang.org/install/manual/) provides platform-specific alternatives.

The repository is private at this release. A reader needs access granted by its owner and working Git authentication. A 404 or authentication failure does not indicate a failed mathematical proof. Do not put access tokens in scripts or committed URLs.

The optional evidence launcher requires Python **3.10 or newer**, with no third-party packages. It only runs Lean and checks logs; it does **not** run the separate ATL-to-ACG Python implementation. The direct Lean commands below work without this launcher.

Use a new checkout for reproduction rather than resetting a working copy containing your own edits. On Windows, install the same official tools; use `python` or `py -3` where your installation does not expose `python3`. The Git and Lake commands are otherwise the same. The automated workflow checks the Linux route; native Windows/macOS runs are not claimed as newly tested here.

## 2. Clone the correct branch and preserve the pinned versions

```bash
git clone --branch codex/lean-baseline https://github.com/david-arruga/ATL-LEAN.git
cd ATL-LEAN
git rev-parse HEAD
git status --short
lake env lean --version
lake exe cache get
```

Record the full commit printed by `git rev-parse HEAD`. A branch can advance. For an exact previous run, use the commit in its `report.json` in a separate clone with `git switch --detach FULL_COMMIT_SHA` before checking.

`lean-toolchain` selects **Lean 4.33.1**. `lakefile.toml` requests mathlib `v4.33.1`; `lake-manifest.json` pins it to `0df444a360eaa60ab8c11dca51a86af692955474` and also pins the other dependencies. Elan obtains the selected toolchain when needed. The cache command downloads matching mathlib build artifacts.

**Do not run `lake update`, delete the manifest, or change the toolchain to the latest release in order to reproduce this result.** That would create a different dependency snapshot. Internet access and enough disk space for Lean/mathlib are needed. Download failures, exhausted disk space and interrupted builds are environment failures, not disproofs of the theorem.

Downloading only `ATLCompilation.lean` is not sufficient: its imports and package configuration are required. Cloning is preferred to a ZIP because it records the exact commit and supports the evidence launcher. An extracted complete GitHub source ZIP can use the direct Lake commands, but the Git-based report script expects an actual checkout.

## 3. Check the primary contribution

### Direct commands: no Python needed

```bash
lake build ATLExecutable
lake env lean Verification/Compilation.lean
```

`ATLExecutable` imports the revised semantic compilation development. The second command prints the actual scope and contract, selected theorem signatures, and 12 explicit axiom-dependency reports. This entry point does not import `Centraltheorem2`.

A typical dependency line has the form

```text
'ATLCompilation.compile_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Other selected declarations can have a subset of those dependencies. Exact line numbers and the total number of build jobs are not the success criterion. Both commands must return successfully; read the statements as well as the dependency lines.

### Automated evidence report

```bash
python3 scripts/verify_claims.py --scope compiler
```

This runs the targeted build and the same inspection file. It checks that **all 12 expected reports** are present exactly once and that every listed axiom belongs to the allowlist. Missing, duplicate or truncated reports fail, as do `sorryAx`, project-specific axioms and native-evaluation axioms. Its final successful summary is

```text
CHECKED 12 selected declarations: no dependencies outside the allowlist.
```

It prints an evidence directory under `.lake/verification/`. Keep its `report.json`, `build.log`, `Compilation.log` and `lean-version.log`. The report records the actual commit, source hashes, toolchain, working-tree status, scope and axiom lists. A modified working tree is recorded, not disguised as the published snapshot.

## 4. Check the additional finite decision and cost results

```bash
python3 scripts/verify_claims.py --scope all
```

This runs the **existing full default `lake build`**, then checks both reader entry points: the 12 compilation declarations plus 5 finite-decision/cost declarations. Expected successful summary:

```text
CHECKED 17 selected declarations: no dependencies outside the allowlist.
```

The corresponding direct commands are

```bash
lake build
lake env lean Verification/Compilation.lean
lake env lean Verification/FiniteDecision.lean
```

The default build preserves historical targets, including `Centraltheorem2`. It can therefore emit historical warnings. The selected-declaration audit is deliberately separate: a successful default build is **not** a declaration that every historical proof is complete or free of additional axioms. See [the module map](PROJECT_MAP.md).

To execute a small, kernel-checked finite regression file rather than just inspect signatures:

```bash
lake build ACGFiniteInputDecisionRegression
lake env lean ACGFiniteInputDecisionRegression.lean
```

Those examples concern concrete inputs. They supplement, but do not replace, the universal compilation and decision theorems. They are not the primary reason the compiler is correct.

## 5. What the output means mathematically

There are three different checks:

**Build:** Lean elaborates definitions and proof terms for the requested targets, checking them against their formal types. Up-to-date compiled dependencies may be reused.

**Axiom dependencies:** `#print axioms` reports the transitive axiom dependencies of a declaration. The reader check allows only `propext` (propositional extensionality), `Classical.choice` (classical choice) and `Quot.sound` (quotient soundness). It fails rather than accepting a proof placeholder as evidence. This follows the Lean community's [verification advice](https://leanprover-community.github.io/templates/did_you_prove_it.html).

**Meaning of the formal statement:** a human must still inspect whether the definitions and assumptions express the intended mathematics. The compiler theorem says acceptance is equivalent to satisfaction; the later finite decision theorem adds a particular executable decision. Neither theorem's name substitutes for its statement. Neither certifies the independent Python implementation.

The Python launcher is not another proof kernel. Its unit tests only check handling of successful and defective logs. The underlying proof evidence remains Lean's declarations and the inspected dependency closure.

## 6. Caches, trust and a stronger reproduction boundary

A fresh source checkout avoids silently using this project's old local build products. `lake exe cache get` still deliberately uses compiled **dependency** artifacts. Existing checkouts and CI can also reuse project builds. A log marked `Replayed` is not a fresh source check of that module.

Thus these commands do not amount to rebuilding every mathlib dependency from source or running an independent kernel implementation. Their trust boundary includes the pinned Lean toolchain and whichever compiled artifacts are reused. For a no-cache rebuild, use a separate environment and document that larger verification procedure explicitly; no such all-dependencies rebuild is claimed by this guide's CI evidence.

Do not run destructive cleanup commands in your development tree to obtain a stronger-looking check. Keep the exact source/dependency snapshot and the resulting logs.

## 7. Reading in VS Code

Open the **repository folder**, not an isolated file. With the Lean 4 extension, open `Verification/Compilation.lean`; the information panel shows the printed contracts. Follow the source links from [RESULTS.md](RESULTS.md) or use go-to-definition on a theorem name. The guided order is in [READING_GUIDE.md](READING_GUIDE.md).

If a browser-hosted development environment is used instead, select `codex/lean-baseline` and apply the same commands in that checkout. This does not change the proof contract or grant access to a private repository. No new cloud service or public deployment is required by this release.

## 8. Troubleshooting without changing the mathematics

| Symptom | Check first |
|---|---|
| `lake` not found | Complete elan installation, reopen the terminal and check PATH. |
| Wrong Lean version | Run from the directory containing this checkout's `lean-toolchain`; do not change it to match a global installation. |
| Missing imported object file | Run the documented target build before `lake env lean`; verify that dependency download succeeded. |
| GitHub authentication/404 | Confirm account permission and the selected branch. |
| Network, disk, or process interruption | Resolve the environment failure; preserve the log and retry the same snapshot. |
| A selected report is missing or contains an unapproved axiom | Treat verification as failed. Inspect the exact declaration and log; do not expand the allowlist to make the result green. |

## 9. Recorded checks and preservation

The workflow exercises the compiler route and the full route using these same scripts, and retains reports as a private Actions artifact with seven-day retention. Save a local copy when long-term evidence is needed. [The reader-release checkpoint](CHECKPOINT_2026_09_21_READER_GUIDE.md) records what was actually run, the revision and the limits.

The original theorem/cost snapshot is `1aa6f31bb55bdcdb6224fefbabd8c048b3fa73e8`. It predates `Verification/` and the launcher. To reproduce that exact older snapshot, build its original targets and inspect its original source files; do not expect the newer helper files to be present.

For background only: the [PFR repository](https://github.com/teorth/pfr) is a useful example of putting a mathematical statement, a reading path and build instructions before development history. Its results and code are not dependencies or evidence for ATL-LEAN.
