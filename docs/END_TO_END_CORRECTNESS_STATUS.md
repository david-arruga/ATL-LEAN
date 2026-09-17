# End-to-end ATL -> ACG -> finite arena -> Buchi solver correctness

Date: 17 September 2026. Branch: `codex/lean-baseline`.

This checkpoint supersedes the older *pending connection* statements in
`docs/FINITE_ARENA_STATUS.md`. That older file remains useful as the historical
record of the finite-arena construction, but its final “next obligation” no
longer describes the current state.

## Verified end-to-end result

The correctness chain is now connected all the way from the finite indexed
solver back to ATL semantics.

Verified modules in the final chain:

- `ACGFiniteEnumeration.lean`: executable duplicate-free vertex listing.
- `ACGFiniteAdjacency.lean`: exact indexed adjacency/owner/Buchi vectors.
- `ACGFiniteArenaRoundtrip.lean`: non-state semantic successor completeness.
- `ACGFiniteStatePruning.lean`: arbitrary satisfying semantic state models can
  be pruned to executable minimal supports.
- `ACGFiniteStrategyTransport.lean`: indexed/semantic bridge utilities.
- `ACGFiniteAcceptTransport.lean`: finite Accept winning implies semantic Accept
  winning.
- `HistoricalGameDisjoint.lean`: positional Accept and historical winning Reject
  cannot coexist.
- `ACGFiniteRejectTransport.lean`: local relation preserving the only required
  support/model mismatch.
- `ACGFiniteRejectWinning.lean`: finite Reject winning implies a semantic
  historical Reject win and hence non-acceptance by Accept.
- `ACGFiniteSolverCorrectness.lean`: `solveMask = true` iff the corresponding
  semantic ACG position is Accept-winning.
- `ACGFinitePipeline.lean`: initial-state solver bit iff ACG acceptance iff ATL
  satisfaction.
- `ACGFiniteInitialIndex.lean`: concrete `idxOf` lookup of the initial solver
  index and the final theorem at that actual index.

Latest correctness checkpoint commit:
`c651def5060a9d363ab58b785e0bffe276613439`.

GitHub Actions run `35237793389`, build job `105258078462`: `lake build`
succeeded with 810 jobs. `ACGFiniteInitialIndex` built in 8.1 seconds after
cache restoration; the full workflow spent substantially longer restoring and
saving the ~2.4 GB Lake cache, so wall-clock CI time is not an implementation
runtime measurement.

The explicit axiom queries for the final initial-index module report only:

- `propext`
- `Classical.choice`
- `Quot.sound`

for `initialVertex_mem`, `vertexAt_initialIndex`,
`solveMask_initialIndex_iff_accepts`, and `atl_solveMask_iff_models`.
No query contains `sorryAx`.

The final logical statement has the form

`solveMask (adjacency ...) (buchiVector ...) [initialIndex] = true`
`<-> models C C.s0 f`.

For a concrete executable `Program`, `initialIndex` itself is computed by
`List.idxOf` on `vertexList` using the executable program state
`initialState p`; it does not depend on the noncomputable semantic transition
function of `programACG`.

## Scope of the claim

This is a Lean correctness theorem for the formalized finite pipeline. It is
not a certification of the separate Python implementation.

The generic executable-facing theorem assumes an explicit finite CGS listing
(`Listing C`) and a Boolean labelling function `letter` together with the proof
that `letter s a = true` iff the mathematical CGS labelling holds. These are
representation data for the finite input, not additional ATL semantic
assumptions.

The theorem specializing an abstract `ATLForm` uses the deliberately
noncomputable logical encoder `encodeCoal` for predicate-valued coalitions.
Actual executable front-end inputs supply Boolean coalition codes directly.
Therefore:

- correctness of the mathematical ATL specialization is verified;
- the initial-index lookup for a concrete `Program` is executable;
- no claim is made that arbitrary Prop-valued coalitions can be computed from
  black-box propositions.

## Complexity status after correctness closure

Already verified independently in Lean:

1. Compiler cost: `ATLExecutable.compileTimed_linear`
   gives an explicit linear abstract-operation bound
   `(12 + 4*k) * inputNodeCount` when coalition-complement cost is bounded by
   `k`.
2. Indexed Buchi solver cost: `BuchiSolver.Indexed.Cost.solveMaskTimed_bound`
   gives
   `n + 5 + (n + 1) * (60 + 100*n + 82*m)`, where `m` is the adjacency edge
   count; for a nonempty total arena, `solveMaskTimed_nm` gives the simpler
   bound `600 * (n*m)`.

Not yet closed end-to-end:

- a verified construction-time bound for the *current* solver-facing finite
  arena;
- a formal relation from its concrete vertex/edge counts to the thesis symbols
  `q`, `T`, and formula size;
- the thesis reduced-arena `O(qT)` construction bound in the variable-agent
  setting.

The current `Listing` deliberately enumerates every Boolean coalition code.
Since `CoalitionCode Agt = Agt -> Bool`, this is potentially exponential in the
number of agents. Therefore the present generic implementation must not be
advertised as having the thesis `O(qT)` arena-construction bound when the agent
set is part of the asymptotic input. The fixed-agent specialization may absorb
this factor as a constant; alternatively, a later optimization can enumerate
only coalition codes actually occurring in compiled transitions.

## First verified arena-size checkpoints

`ACGFiniteEnumerationSize.lean` is now verified in the default build. At commit
`94e7ae20f7073f8891fa44b774b4664bcaa9b0b3`, GitHub Actions run
`35239691029` succeeded and the explicit axiom queries contain only `propext`,
`Classical.choice`, and `Quot.sound`.

It proves, for the current generic `Listing` representation,

- `Fintype.card (CoalitionCode Agt) = 2 ^ Fintype.card Agt`;
- every duplicate-free complete `E.coalitions` list has exactly that length;
- `atomCodeList` inherits the same factor explicitly.

Thus the variable-agent exponential factor is now a Lean theorem about the
current representation, not merely a code-audit observation.

A parallel local reduction has also been verified without replacing the green
arena. `ACGFiniteUsedAtoms.lean`, first built successfully in run `35240846037`,
proves that `schemaAtomList` lists exactly the atoms of the evaluated compiled
schema and that every atom in every executable minimal support belongs to that
syntax-directed list. Consequently, unrelated Boolean coalition codes are not
mathematically needed for the local support-to-atom phase.

The branch head `8571b5957d1ac527b783304e4a9857e9740ffc3c` additionally contains
size lemmas stating that `schemaAtomList` has length at most `schemaSize` and
that each compiled program state therefore uses at most five such atoms, via
`programSchema_size`. Those two newest lemmas are intentionally recorded as
**pending CI verification** until a non-skipped build compiles that exact head
or a descendant containing it.

## Current complexity route

For the final thesis-level composition, the preferred route is currently to
preserve the already verified generic arena and formalize its general size with
the explicit `2^|Agt|` factor, then derive the fixed-agent specialization where
that factor is constant. This avoids reopening the complete correctness chain
solely for an executable enumeration optimization.

The syntax-directed used-atom construction remains a verified local foundation
for a later reduced-arena optimization, but no claim is made yet that the
solver-facing `vertexList` has been replaced by it.

The next mathematical bridge is the CGS move volume. Define a full joint move
code at state `s`, prove that a coalition move and its complementary move combine
bijectively to a full joint move, and use this to relate choice/response products
to the thesis quantity `d_s`; summing these over the explicit state listing gives
`T`. This uses the existing `CGS.num_moves_pos` nonemptiness fact and requires no
new semantic hypothesis.

## Next development block

Formalize the move-volume bridge and then derive vertex/edge bounds for the
current solver-facing arena in terms of program-state count, finite-state count,
`2^|Agt|`, and `T`. After that, specialize to fixed agents and compose with the
already verified compiler and solver bounds.

The exact v0.28 constants for the reduced written arena remain written-mathematics
evidence unless separately proved for that same representation; an asymptotic
bound proved for the expanded executable arena must not be reported as those
exact constants.

No change to the mathematical acceptance theorem, no weakening of hypotheses,
and no `sorry`/new axioms are authorized for that complexity work.
