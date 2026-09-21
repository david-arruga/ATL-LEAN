# Reading the ATL-to-ACG formalization

[Home](../README.md) · [Results and scope](RESULTS.md) · [Check the proofs](VERIFY.md) · [Module map](PROJECT_MAP.md)

## 1. The question the thesis answers

Suppose several agents choose actions in an evolving system. A requirement may ask whether a group of agents can guarantee a temporal objective, regardless of what the others do. Can we compile that requirement into an automaton which accepts exactly the systems where the requirement holds?

**The central result of this project is a formally verified ATL-to-ACG compilation.** The later finite-game solver is an application of that result, not its replacement.

For a formula φ, write Aφ for the compiled automaton. The claim is

> C is accepted by Aφ if and only if C satisfies φ at its initial state.

The automaton depends on the formula, not on a particular system C selected to make the example work. The theorem quantifies over the models in its stated scope. It is not just agreement on a collection of examples.

## 2. Four concepts, without assuming a background in temporal logic

| Concept | Meaning here | Definition to inspect |
|---|---|---|
| Concurrent game structure (CGS) | A system with states, propositions true at each state, legal actions for each agent, and a successor determined by their simultaneous choices. | [`CGS`](../CGS.lean) |
| ATL formula | A specification about what a coalition can force over time. X means next, G always, and U until. | [`ATLForm` and `models`](../ATL.lean) |
| Strategy | A rule selecting legal coalition moves using the finite history of states. Satisfaction quantifies over every outcome compatible with that strategy. | [`Strategy` in CGS.lean](../CGS.lean#L196); [`out_paths` in ATL.lean](../ATL.lean#L59) |
| ACG | An automaton interpreted directly over CGSs. Its transitions express Boolean obligations and strategic choices; its acceptance condition controls infinite continuation. | [ACG definitions and runs](../ACG.lean) |

For example, ⟨⟨A⟩⟩ G safe says that **one strategy for A** keeps `safe` true along every compatible outcome. It does not mean that some favourable run stays safe, or that the other agents cooperate. The statement is relative to a specified starting state.

As an illustration, consider one agent with a `wait` action and a `finish` action. At an unfinished state, `wait` stays there and `finish` reaches an absorbing state labelled `done`. The formula ⟨⟨A⟩⟩ F done holds when A controls that agent: it can choose `finish`. This is an explanatory example, not an additional regression run. F is read as the supported abbreviation `true U done`.

## 3. What the compiler must preserve

The automaton's states represent formula obligations, with positive and negative variants. Transitions delegate checks to smaller obligations, combine them by Boolean connectives, and encode the order of strategic quantifiers.

A silent transition checks another obligation at the **same CGS state**. A strategic transition moves to a successor system state after the coalition choices. The silent transition is not a hidden system action.

A local unfolding equation is not enough. An until obligation must eventually be discharged; accepting a run that postpones it forever would be wrong. Conversely, an always obligation can legitimately continue forever. The Büchi acceptance condition, together with the transition structure, separates those behaviours. Acceptance requires a valid run whose infinite branches satisfy the acceptance condition, not a successful single step or one favourable branch.

The relevant construction is in [`ATLCompilation.lean`](../ATLCompilation.lean): `normalize`, `deltaSpec`, `finiteAutomaton` and `compile`. Start with the definitions and the final statements rather than reading every intermediate lemma in file order.

## 4. The primary theorem, written in Lean

This is an existing declaration, not pseudocode:

```lean
theorem compile_accepts_iff {P Agt S : Type} (f : ATLForm P Agt)
    (C : CGS P Agt S) (hscope : C.InThesisScope) :
    AcceptsCGS C (compile f).automaton ↔ models C C.s0 f
```

It lives in namespace `ATLCompilation`; [the declaration and proof](../ATLCompilation.lean#L3362) can be read directly.

| Fragment | How to read it |
|---|---|
| `P`, `Agt`, `S` | Types of proposition names, agents and system states. |
| `f : ATLForm P Agt` | An arbitrary formula over those propositions and agents. |
| `C : CGS P Agt S` | An arbitrary concurrent model of the corresponding types. |
| `hscope : C.InThesisScope` | The explicit scope of this formulation of the theorem. |
| `(compile f).automaton` | The automaton produced from the formula. |
| `↔` | Both directions: soundness and completeness. |
| `models C C.s0 f` | Truth of the formula at C's initial state. |

`CGS.InThesisScope` is `Finite P ∧ Finite Agt ∧ Nonempty Agt`. The CGS structure already includes a starting state and positive finite local move counts, and a total deterministic transition function on legal joint choices. **It does not require S to be finite.** This semantic compilation theorem is therefore not restricted to the finite-state decision procedure introduced later. See [the actual scope and CGS fields](../CGS.lean#L19).

The run-based contract is proved first by `compile_correct`. Its `Correct` predicate explicitly quantifies over starting states and models in scope. `compile_history_correct`, `compile_positional_correct` and `compile_accepts_iff` then connect it to the acceptance-game presentations. Positionality in an acceptance game means depending on the full game vertex; it is not the assertion that every strategy in the original CGS semantics has been redefined to ignore histories.

## 5. Where soundness and completeness are proved

**Soundness:** from an accepting automaton run, recover the ATL meaning. Boolean and next cases use the local transition obligations. Until and negative globally also need progress: an accepting run cannot indefinitely follow only the rejecting continuation. Positive globally uses an invariant. Look for the `finite_*_sound` lemmas.

**Completeness:** from ATL satisfaction, build an accepting run. This must preserve all relevant opposing choices, not just pick one outcome. Temporal cases use strategy continuations, invariants and progress arguments. Look for `finite_*_complete`.

`finite_correct` combines these cases by induction on formula complexity. `compile_correct` combines that result with `normalize_correct`. The later game/run correspondence is reused rather than assumed as a new axiom. Read [the final assembly](../ATLCompilation.lean#L3200) and follow the named lemmas relevant to the case of interest.

The word `finite` in `finiteAutomaton` refers to the automaton's state representation. It must not be read as an extra finite-CGS-state assumption absent from the theorem.

Some intermediate proofs differ from the written thesis. This repository verifies the formal statements and definitions here; it does not assert that every written paragraph has been transcribed verbatim.

## 6. From mathematical states to an executable compiler

There are related presentations, not one magically identical record type:

1. `finiteAutomaton` uses indexed candidates and is the basis of `compile_correct`.
2. `formulaAutomaton` uses formula-labelled closure states. `formula_indexed_run_iff` and `formula_compile_run_correct` connect it to the indexed presentation.
3. [`ATLExecutable`](../ATLExecutable.lean) allocates occurrence-based references in a `Program`. Its transition schemas and accepting bits are related to formula labels. `compiled_closure_run_iff` and `compiled_run_correct` establish the two-way run correspondence.

Repeated syntax occurrences need not have the same identifier. The proofs must preserve their meaning and lift runs correctly; counting states alone would not establish this.

For executable inputs, coalitions are Boolean membership codes (`Agt → Bool`). `boolean_input_run_correct` connects the compiled coded input to the ATL formula it denotes. That theorem assumes finite agents but does not impose finite S. `atl_encoded_run_correct` also states the logical specialization for a mathematical ATL formula. Its use of `encodeCoal` is noncomputable: it is a representability bridge, not a program that decides arbitrary propositions. See [the exact two signatures](../ATLExecutable.lean#L1528).

The symbolic-table interface additionally proves linear output size and a linear **abstract** construction counter; [RESULTS.md](RESULTS.md) separates the size, value and cost claims.

## 7. The finite model checker is an additional result

For an explicitly enumerated finite model, the project goes further:

```text
coded formula -> compiled Program -> finite acceptance arena
              -> concrete initial index -> Büchi solver -> Bool answer
```

`ACGFiniteInputDecision.decideInputTimed` shares the objects actually computed by these stages and returns an answer and a counter. Its certificates connect the answer to satisfaction and bound that counter. This extension requires a complete finite `Listing`, compatible Boolean labels, and its stated operation prices.

This is **model checking of a supplied model**, not satisfiability over all models. A false answer does not say that the formula has no model. The full decision bound is not the linear bound of the compiler alone.

The current reference solver is general Büchi elimination. An optimized O(NT) route is not a result of this release and is not required to understand or reproduce the original contribution.

## 8. What independent checking establishes

[VERIFY.md](VERIFY.md) gives commands which print the actual theorem signatures and their axiom dependencies. On a source build, Lean checks proof terms against their statements. The separate dependency check matters because Lean also permits users to introduce axioms or incomplete proofs. The selected claims must not depend on either of those.

A reader still needs to assess the **formalization boundary**: whether `models`, runs, the construction and the hypotheses express the intended mathematics. A name like `compile_correct` is not evidence on its own. The definitions, proof terms, dependency reports and representation correspondences are the evidence.

Suggested first read: this guide, the primary statements in [RESULTS.md](RESULTS.md), and [Verification/Compilation.lean](../Verification/Compilation.lean). The solver and cost infrastructure can come afterwards.
