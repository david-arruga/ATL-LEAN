# Results, assumptions and evidence

[Home](../README.md) · [Mathematical guide](READING_GUIDE.md) · [Verification](VERIFY.md) · [Module map](PROJECT_MAP.md)

The primary contribution is **formal correctness of the ATL-to-ACG compilation**. Executable finite-model checking and operation-count bounds are additional results. No claim of first-ever ATL formalization, an optimal model checker, or a new complexity class follows from these proofs.

## 1. Primary result: compilation preserves and reflects truth

For every ATL formula φ in the stated scope, compilation produces an ACG Aφ such that

$$ C\in L(A_\varphi)\quad\Longleftrightarrow\quad C,s_0\models\varphi. $$

This is soundness AND completeness, not only well-typed transitions or successful examples. The compiler is defined independently of the particular model later checked.

| Existing declaration | What it proves | Source |
|---|---|---|
| `ATLCompilation.normalize_correct` | Normalization preserves the signed meaning of the input. | [ATLCompilation.lean](../Lean/ATLCompilation.lean) |
| `ATLCompilation.finite_correct` | Run acceptance from an indexed candidate equals the truth of its formula label. This assembles the Boolean and temporal cases. | [ATLCompilation.lean](../Lean/ATLCompilation.lean) |
| `ATLCompilation.compile_correct` | The run-based compilation contract for every ATL formula. | [Final assembly](../Lean/ATLCompilation.lean#L3285) |
| `ATLCompilation.compile_accepts_iff` | The same compilation theorem at the model's initial state using `AcceptsCGS`. | [Acceptance statement](../Lean/ATLCompilation.lean#L3362) |
| `ATLCompilation.formula_compile_run_correct` | Correctness of the formula-labelled presentation, at any starting state. | [Formula-labelled result](../Lean/ATLCompilation.lean#L3787) |
| `ATLCompilation.formula_compile_accepts_iff` | Its initial-state `AcceptsCGS` counterpart. | [ATLCompilation.lean](../Lean/ATLCompilation.lean#L3799) |

The `InThesisScope` hypotheses are finite proposition and agent types, with a nonempty agent type. The `CGS` data already supplies positive finite local move counts and a total deterministic transition on legal joint moves. Its state type **need not be finite**. Strategies use state histories. See [CGS.lean](../Lean/CGS.lean) and [ATL.lean](../Lean/ATL.lean); the printed signatures, not this abbreviation, are authoritative.

`Centraltheorem2.lean` was historical material with project-specific axioms. It and the auxiliary `LTLtoAutomata.lean` have been removed from the active tree and build, with their versions preserved in Git history. Four unused unfolding axioms (`ag_unfold`, `au_unfold`, `neg_ag_unfold`, `neg_au_unfold`) were also retired from `ATL.lean`. None occurs in the checked dependency reports for the advertised results. These historical assumptions are **not** evidence for the revised compilation. [See the integration record](MAIN_INTEGRATION.md).

## 2. Executable realization of the compilation

[ATLExecutable.lean](../Lean/ATLExecutable.lean) connects an occurrence-indexed executable representation to the mathematical automata. In particular:

| Declaration | Meaning |
|---|---|
| `compiled_run_correct` | The compiled occurrence representation has the correct normalized formula meaning. |
| `boolean_input_run_correct` | Coded input compilation accepts exactly the models satisfying the decoded ATL input. |
| `atl_encoded_run_correct` | Logical specialization to mathematical ATL through a coalition encoder. |
| `compileInput_table_size` | At most 4N signed entries and 20N transition-schema nodes for the symbolic table. |
| `compileTimed_value` | Removing the counter gives the verified root and symbolic table. |
| `compileTimed_linear` | Abstract table-construction counter at most (12+4κ)N when κ bounds coalition-complement charges. |

N counts coded input constructors before the formalized normalization, not characters or arbitrary formula-string lengths. The coded run theorem assumes finite agents; it does not require a finite state space. Actual executable inputs supply Boolean coalition codes. The classical `encodeCoal` bridge for predicate-valued coalitions does not decide arbitrary propositions.

The runtime claim is for a specific source-level counter. Output size is not a peak-memory theorem, and a symbolic alphabet description is not explicit enumeration of every valuation.

## 3. Additional result: finite model checking

[ACGFiniteInputDecision.decideInputTimed](../Lean/ACGFiniteInputDecision.lean) returns `Bool × Nat`. It compiles a program, constructs and packages the game, finds the concrete initial index and solves the game, sharing intermediate results.

`input_decision_certificate` establishes both the answer's equivalence to ATL satisfaction and a bound for that same run's counter. The interface supplies finite agent/state types, complete duplicate-free `Listing` enumerations, and a Boolean letter corresponding to mathematical labels. Reading a file and producing those proof-carrying inputs is outside this implementation contract.

The finite decision function uses `compileInputProgramTimed`, which keeps the `Program` and costs at most 4N+1, hence at most 5N. This differs from the separately materialized-table interface `compileTimed`: local transition preparation is charged later. **Do not add both complete compiler budgets to the same execution.**

## 4. Additional result: a closed bound for the composed counter

| Declaration | Guarantee |
|---|---|
| `ACGFiniteExplicitDecisionBound.input_polynomial_certificate` | Correct answer and counter ≤ F(N,T,2^g,s;π). |
| `ACGFiniteExplicitDecisionBound.atl_polynomial_certificate` | Logical ATL specialization of that certificate. |
| `ACGFiniteDecisionPolynomialGrowth.inputPolynomial_coefficients` | Exact nonnegative coefficients in N, with degree at most three. |
| `ACGFiniteDecisionPolynomialGrowth.fixed_cgs_cubic_certificate` | For a fixed CGS, listing and prices, counter ≤ F(1,T,2^g,s;π)N³. |

Here T is the sum of all complete joint-move profiles over model states, g the agent count, s the state count, and π the explicit operation prices. Several profiles leading to one successor still count separately in T. The full formula for F and its evidence are in [the polynomial checkpoint](CHECKPOINT_2026_09_18_EXPLICIT_POLYNOMIAL_COST.md) and [the definition](../Lean/ACGFiniteExplicitDecisionBound.lean).

**The cubic corollary is an upper bound, not a lower bound or optimality result.** It fixes the whole CGS and prices, not just g. It does not replace the linear symbolic-compilation theorem. If g varies, 2^g is retained. The written reduced/indexed arena has a different O(N²T²) composition argument under its own access assumptions; that is not the complexity theorem of this expanded Lean implementation.

## 5. What a successful check establishes

[The reader checks](VERIFY.md) compile the selected dependencies, print the actual signatures, and inspect transitive axiom dependencies of 12 compilation declarations (17 when adding the finite certificates). The allowed dependencies are subsets of `propext`, `Classical.choice`, `Quot.sound`. Missing reports, `sorryAx`, project axioms and native-evaluation axioms fail the checker.

These are scoped checks, not a proof that every informal description is correct. Cached dependencies may be reused. The source-to-mathematics correspondence still requires reading the definitions and hypotheses; a green check does not establish it by interpreting an English theorem title.

## 6. What is outside this release

The results do not certify the independent Python repository, all paragraphs of the LaTeX text verbatim, input parsing/loading, physical elapsed time, bit complexity, memory or backend allocation. They do not implement ACG nonemptiness or ATL* compilation. They do not establish an O(NT) complete optimized route or an advantage over other model checkers.

These exclusions delimit the current result; they are not newly opened obligations for closing the original stage.

## 7. Versioned evidence

The [verification record](verification/2026-12-09.md) identifies the successful
source-layout revision used by the current reproduction commands. The thesis
v0.30 entries below are historical edition records, not a claim that v0.30 is
the latest manuscript.

- Original mathematical/code snapshot documented by thesis v0.30: `1aa6f31bb55bdcdb6224fefbabd8c048b3fa73e8`, checked by [CI 35389925770](https://github.com/david-arruga/ATL-LEAN/actions/runs/35389925770).
- Thesis-delivery checkpoint and previous reader entry: `c429d2f7cc7a29afddf491bde60eac837bd2f0b5`.
- Official entry: `main`, in the same repository. It contains the retained proof modules, guides and checking entry points. [Main integration](MAIN_INTEGRATION.md) records the transition and exclusions; [the earlier reader record](CHECKPOINT_2026_09_21_READER_GUIDE.md) remains historical. Current CI reports record their own exact commit and file hashes.

Thesis v0.30 was delivered separately as a 136-page PDF and LaTeX package. It is not hosted here, and this documentation update is not a new thesis revision. The [delivery record](CHECKPOINT_2026_09_19_THESIS_V030.md) provides the file identities and hashes, not a permanent download URL.
