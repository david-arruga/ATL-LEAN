# ATL → ACG: a formally verified compilation

**Lean formalization accompanying David Arruga's thesis, _Compilation from Alternating-Time Temporal Logic to Automata over Concurrent Game Structures_.**

The central contribution is the **construction of an ACG from an ATL formula, together with formal proofs of soundness and completeness**. The automaton accepts exactly the concurrent game structures that satisfy the formula. A verified finite-model decision procedure and explicit operation-count bounds build on that result.

> **Official entry:** [ATL-LEAN](https://github.com/david-arruga/ATL-LEAN), on `main`. A normal clone contains the complete current Lean project; no development-branch selection is needed. The repository remains private, so readers need authorized access.

[Understand the theorem](docs/READING_GUIDE.md) · [Results and assumptions](docs/RESULTS.md) · [Verify it yourself](docs/VERIFY.md) · [Explore the code](docs/PROJECT_MAP.md)

## The main mathematical statement

ATL expresses what a coalition of agents can guarantee over time. A concurrent game structure (CGS) describes the system in which the agents act. An automaton over CGSs (ACG) is a different representation of the requirement, with its own notion of acceptance.

For the automaton Aφ compiled from φ, the theorem is

$$ C\in L(A_\varphi)\quad\Longleftrightarrow\quad C,s_0\models\varphi. $$

**Soundness:** an accepted model really satisfies the requirement. **Completeness:** every model satisfying it is accepted. The result quantifies over formulas and models in the stated scope; it is not just a test of particular examples.

The primary declarations are in **[ATLCompilation.lean](ATLCompilation.lean)**:

| Declaration | Role |
|---|---|
| `compile_correct` | Main run-based correctness contract for the compilation. |
| `compile_accepts_iff` | Acceptance at the initial state is equivalent to ATL satisfaction. |
| `formula_compile_run_correct` | The same result for the formula-labelled automaton presentation. |

The theorem uses perfect-information state-history semantics. `CGS.InThesisScope` requires finite propositions and a finite nonempty agent set; `CGS` supplies finite nonempty local moves and a total deterministic transition on legal joint choices. **The semantic theorem does not require a finite CGS state space.** See the [actual assumptions and statement](docs/READING_GUIDE.md#4-the-primary-theorem-written-in-lean).

[ATLExecutable.lean](ATLExecutable.lean) then connects an occurrence-indexed executable compiler to those mathematical presentations by two-way run correspondences. It also proves symbolic output-size and abstract construction-cost bounds. The distinction between mathematical coalitions and executable Boolean codes is explained in the [reading guide](docs/READING_GUIDE.md).

## Start with the theorem, then the application

```text
                    PRIMARY CONTRIBUTION
ATL formula ─── verified compilation ───► ACG
             soundness + completeness      │
                                           │ finite, explicitly listed CGS
                                           ▼
                              acceptance game → solver → YES/NO
                                  additional decision/cost results
```

For finite enumerated inputs, **[ACGFiniteInputDecision.decideInputTimed](ACGFiniteInputDecision.lean)** builds and solves the game and returns `Bool × Nat`: answer and operation counter. Its certificates establish the correct answer and an input-only bound F(N,T,2^g,s;π). These are additional results, not the definition of the main compilation theorem.

The symbolic compiler is linear under its declared model. The complete expanded implementation has a conservative polynomial counter bound and a fixed-CGS cubic corollary. It is **not** claimed to be an optimal O(NT) implementation or a certificate of physical running time. [Read the complete result inventory](docs/RESULTS.md).

## Verify the primary contribution

Install Git and Lean through [the official instructions](https://lean-lang.org/install/), then use a new checkout:

```bash
git clone https://github.com/david-arruga/ATL-LEAN.git
cd ATL-LEAN
lake exe cache get
lake build ATLExecutable
lake env lean Verification/Compilation.lean
```

Lean and mathlib are pinned to **4.33.1**. Keep `lean-toolchain` and `lake-manifest.json`; do not update them to reproduce this snapshot.

The inspection file prints theorem statements and 12 axiom-dependency reports. For automatic coverage checks and saved evidence (Python 3.10+, standard library only):

```bash
python3 scripts/verify_claims.py --scope compiler
# Additional finite decision and cost certificates, plus the full default build:
python3 scripts/verify_claims.py --scope all
```

Success requires all selected reports and no dependencies outside `propext`, `Classical.choice`, `Quot.sound`. The helper rejects missing reports, `sorryAx`, custom axioms and native-evaluation axioms. It does not replace Lean's kernel or the reader's assessment of the definitions. Full instructions, expected output, cache/trust boundaries and troubleshooting are in **[VERIFY.md](docs/VERIFY.md)**.

**Active source:** the retired `Centraltheorem2.lean` and auxiliary `LTLtoAutomata.lean` are no longer in the current tree or build targets. Their versions remain recoverable from Git history. Four unused historical unfolding axioms were also retired from `ATL.lean`; no proved theorem or algorithm was rewritten. The selected dependency checks are still necessary: a green build is not a substitute for reading the formal statements. [Integration and provenance](docs/MAIN_INTEGRATION.md).

## Where to read next

| Reader's question | Entry point |
|---|---|
| What are ATL, ACG, strategies, soundness and completeness? | [Mathematical reading guide](docs/READING_GUIDE.md) |
| Which exact statements are proved, under which hypotheses? | [Results and scope](docs/RESULTS.md) |
| How can I check the proof and understand success or failure? | [Independent reproduction guide](docs/VERIFY.md) |
| How do the source files fit together? | [Module map and historical index](docs/PROJECT_MAP.md) |
| What changed when this became the official main branch? | [Integration and evidence](docs/MAIN_INTEGRATION.md) |

The proof modules keep their root paths to preserve imports, previous references and history. `docs/` provides a reader-oriented organization; `Verification/` holds checking entry points, and `scripts/` the evidence helpers. The module map distinguishes definitions, algorithms, correctness proofs, cost bounds, examples and historical records.

## Thesis, Python and scope

The revised thesis **v0.30 (19 September 2026, 136 pages)** was delivered separately with its LaTeX sources. The [delivery record](docs/CHECKPOINT_2026_09_19_THESIS_V030.md) identifies the files and hashes; the PDF and MAIN are **not hosted in this repository**. This consolidation does not replace that document or claim a new thesis revision.

The independent [Python implementation](https://github.com/david-arruga/Compilation-from-ATL-to-ACG/tree/codex/thesis-alignment) has its own tests and measurements. **These Lean theorems do not certify that Python code.** Nor do they certify every paragraph of the written thesis verbatim, parsing/loading arbitrary models, machine-time or memory bounds, nonemptiness or ATL* compilation.

The original proof/cost snapshot remains `1aa6f31bb55bdcdb6224fefbabd8c048b3fa73e8`. The current main branch consolidates those results and the reader checks while preserving the proved definitions and proofs; the limited removal of obsolete declarations is recorded separately. Earlier branch names in dated checkpoints identify past runs, not a branch a reader must select. [Earlier milestones remain available](docs/PROJECT_MAP.md#checkpoints-provenance-rather-than-the-front-page).
