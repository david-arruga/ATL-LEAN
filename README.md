# ATL → ACG: a formally verified compilation

**David Arruga — _Compilation from Alternating-Time Temporal Logic to Automata over Concurrent Game Structures_**

How can a requirement about the strategic abilities of several agents be represented by an automaton? This project constructs an automaton over concurrent game structures (ACG) from an alternating-time temporal logic (ATL) formula, and verifies that the construction preserves **exactly** the meaning of the formula.

$$
\mathcal C\in\mathcal L(\mathcal A_\varphi)
\quad\Longleftrightarrow\quad
\mathcal C,s_0\models\varphi.
$$

**Soundness** says that an accepted system satisfies the requirement. **Completeness** says that every system satisfying it is accepted. The automaton is constructed from the formula, independently of the particular system to which it will later be applied.

[**Reading guide**](docs/READING_GUIDE.md) · [**Exact results and assumptions**](docs/RESULTS.md) · [**Verification instructions**](docs/VERIFY.md) · [**Documentation index**](docs/README.md)

## What is being constructed?

ATL describes what a coalition can guarantee, regardless of the compatible choices of the other agents. For example,

$$
\langle\langle A\rangle\rangle(\mathrm{safe}\ U\ \mathrm{done})
$$

requires one strategy for coalition A that reaches `done` on every compatible outcome, with `safe` true at every earlier state. A single favourable path is not enough.

The compiler turns this requirement into a finite collection of **formula obligations**. A transition explains how an obligation can be checked now or continued after the agents move. A Büchi condition rules out infinite postponement where progress is required. The correctness proof connects those local and infinite behaviours back to ATL's strategy semantics.

The central result is the formula-to-automaton correspondence. Supplying a finite
CGS then gives a further application: construct its acceptance game, solve the
Büchi objective and return the model-checking answer.

The [conceptual tour](docs/READING_GUIDE.md) follows the example through strategies, normalization, closure, Boolean and strategic transitions, the four temporal cases, and the two directions of correctness. Each stage points to the thesis and to the corresponding Lean definitions or proofs. No prior expertise in temporal logic is assumed; familiarity with sets, quantifiers and induction is sufficient to start.

## Main theorem and scope

The main statements are in [**ATLCompilation.lean**](Lean/ATLCompilation.lean):

| Declaration | Mathematical role |
|---|---|
| `compile_correct` | Run-based correctness of the compiled automaton, over models in scope and every starting state. |
| `compile_accepts_iff` | Acceptance of the model from its initial state is equivalent to ATL satisfaction. |
| `formula_compile_run_correct` | The corresponding result for the formula-labelled presentation. |

The semantic theorem uses perfect-information **state-history strategies**, a finite proposition type and a finite nonempty agent type. A CGS supplies an initial state, finite nonempty local move sets and a total deterministic transition on legal joint choices. **The CGS state space need not be finite.** Finiteness of the system's states is an additional condition for the later effective model checker, not for this semantic compilation theorem. [Read the actual statement and hypotheses](docs/READING_GUIDE.md#9-the-formal-statement-and-its-scope).

[**ATLExecutable.lean**](Lean/ATLExecutable.lean) connects the mathematical construction to an occurrence-indexed compiler through two-way run correspondences. Repeated formula occurrences may have different identifiers; their meanings and acceptance are related by proofs, not assumed identical.

## Additional verified results

| Result | What is established |
|---|---|
| Symbolic compilation size and cost | Linear output-size and abstract operation-count bounds, with normalization and coalition-operation charges specified by the selected interface. |
| Finite model checking | `ACGFiniteInputDecision.decideInputTimed` constructs and solves the acceptance game, finds its actual initial index and returns an answer and a counter. |
| Complete abstract cost | The same execution has a bound F(N,T,2^g,s;π), with a conservative cubic upper bound in formula size when the CGS and prices are fixed. |

These results extend the compilation theorem; they do not replace it. [RESULTS.md](docs/RESULTS.md) gives the declarations, variables, representations and hypotheses. A symbolic alphabet is not an enumeration of every valuation; a counter is not a wall-clock or peak-memory bound. This reference implementation is not claimed to be an optimal O(NT) model checker.

## Verify the central contribution

Install Git and Lean using the [official Lean instructions](https://lean-lang.org/install/).
The repository is currently private and requires authorized Git access. These
commands select a fixed source revision with a successful full verification run:

```bash
git clone --no-checkout https://github.com/david-arruga/ATL-LEAN.git
cd ATL-LEAN
git checkout --detach 38522f90a0b2c1115db61d56809e2e57ec133aeb
lake exe cache get
lake build ATLExecutable
lake env lean Lean/Verification/Compilation.lean
```

The repository pins Lean and mathlib to **4.33.1**. Preserve `lean-toolchain` and `lake-manifest.json` when reproducing this version. The inspection command prints the formal statements and **12 selected axiom-dependency reports**.

For recorded evidence and automatic coverage checks, use Python 3.10 or later (standard library only):

```bash
python3 scripts/verify_claims.py --scope compiler
# Include the finite decision/cost extension and the complete active build:
python3 scripts/verify_claims.py --scope all
```

The second route checks **17 selected declarations, including the same 12**. The helper requires every selected report and rejects dependencies outside `propext`, `Classical.choice` and `Quot.sound`, including `sorryAx`, project-specific axioms and native-evaluation axioms. It saves the exact revision, source hashes and logs.

**Compiling ATL into an ACG and building the Lean project are different operations.** The first computes a mathematical representation; the second checks the implementation and proof terms. Successful checking establishes the formal statements under their stated definitions and assumptions. It is not a proof obtained merely by running some examples.

See [VERIFY.md](docs/VERIFY.md) for expected output, dependency-cache boundaries
and troubleshooting. [Run 35610397212](https://github.com/david-arruga/ATL-LEAN/actions/runs/35610397212)
checked the exact revision selected above, including both inspection routes.
The [verification record](docs/verification/2026-12-09.md) identifies its scope
and the relationship to this documentation update. Later runs identify their
own checked commits; documentation checks report separately from Lean checks.

## Reading routes and source layout

| Your question | Start here |
|---|---|
| Why do closure, strategic atoms and Büchi have this form? | [Conceptual tour](docs/READING_GUIDE.md) |
| Which written edition do the guide’s thesis references use? | [Historical v0.30 edition and page map](docs/thesis/README.md) |
| What does each intermediate theorem establish? | [Results inventory](docs/RESULTS.md) and [proof route](docs/READING_GUIDE.md#8-why-the-translation-is-correct) |
| How can I reproduce the checks? | [Verification guide](docs/VERIFY.md) |
| How are the modules connected? | [Repository map](docs/PROJECT_MAP.md) and [complete index](docs/MODULE_INDEX.md) |

All 74 project Lean files are grouped in **[`Lean/`](Lean/README.md)**, including `Lean/Verification/` for the inspection entry points. `docs/` provides the conceptual and mathematical routes, and `scripts/` the evidence and navigation tools. The [complete module index](docs/MODULE_INDEX.md) lists every file and its direct project imports. Lake uses `Lean/` as its source directory, so logical module names and theorem names are unchanged. Retired axiomatic attempts are absent from the active build but remain recoverable in Git history; see [integration and provenance](docs/MAIN_INTEGRATION.md).

## Relationship to the thesis and other software

Numbered thesis references in the conceptual tour refer specifically to the
**historical research revision v0.30 (19 September 2026)**. They are not page
references to the later, independently versioned PATH1 and PATH2 manuscripts.
The repository's formal statements and their hypotheses are given in
[RESULTS.md](docs/RESULTS.md) and the linked Lean sources.

[**Thesis v0.30 and reading map**](docs/thesis/README.md).
The thesis page identifies the 136-page research revision and its page references; hosting its PDF in the repository is still pending.

The written and formal developments use some different intermediate proofs and
representations. In particular, the written indexed-arena bound and this Lean
implementation's composed counter are distinguished in
[the cost contract](docs/RESULTS.md#4-additional-result-a-closed-bound-for-the-composed-counter).

The [independent Python model checker](https://github.com/david-arruga/Compilation-from-ATL-to-ACG/tree/codex/thesis-alignment) has its own tests and measurements. These Lean results do **not** certify that Python program, parsing or loading arbitrary files, physical runtime, memory, ACG nonemptiness, or ATL* compilation. Those boundaries are listed in [RESULTS.md](docs/RESULTS.md); they are not missing steps in the advertised compilation theorem.

## Citation and contributions

Use [CITATION.cff](CITATION.cff) for software attribution and include the exact
Git commit used. The manuscripts have separate bibliographic identities.
[CONTRIBUTING.md](CONTRIBUTING.md) explains the review and checking process;
[CHANGELOG.md](CHANGELOG.md) records presentation changes. The
[documentation index](docs/README.md) separates current guides from historical
milestones.
