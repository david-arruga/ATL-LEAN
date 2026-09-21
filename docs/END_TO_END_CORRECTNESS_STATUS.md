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

The explicit axiom queries for the final initial-index module report only
`propext`, `Classical.choice`, and `Quot.sound`. No query contains `sorryAx`.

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

## Complexity status after correctness closure

Already verified independently in Lean:

1. Compiler cost: `ATLExecutable.compileTimed_linear` gives an explicit linear
   abstract-operation bound `(12 + 4*k) * inputNodeCount` when coalition
   complement cost is bounded by `k`.
2. Indexed Buchi solver cost: `BuchiSolver.Indexed.Cost.solveMaskTimed_bound`
   gives `n + 5 + (n + 1) * (60 + 100*n + 82*m)`; for a nonempty total arena,
   `solveMaskTimed_nm` gives `600 * (n*m)`.

Not yet closed end-to-end:

- a verified construction-time bound for the *current* solver-facing finite
  arena;
- the full formal relation from its concrete vertex/edge counts to `q`, `T`,
  and formula size;
- the reduced-arena v0.28 constants for the variable-agent setting.

The current `Listing` deliberately enumerates every Boolean coalition code.
Since `CoalitionCode Agt = Agt -> Bool`, this is potentially exponential in the
number of agents. Therefore the present generic implementation must not be
advertised as having the thesis `O(qT)` arena-construction bound when the agent
set is part of the asymptotic input. The fixed-agent specialization can absorb
this factor as a constant.

## Verified arena-size checkpoints

### Full coalition enumeration

`ACGFiniteEnumerationSize.lean` was first verified at commit
`94e7ae20f7073f8891fa44b774b4664bcaa9b0b3`, GitHub Actions run
`35239691029`. It proves:

- `Fintype.card (CoalitionCode Agt) = 2 ^ Fintype.card Agt`;
- every duplicate-free complete `E.coalitions` list has exactly that length;
- `atomCodeList` inherits that factor explicitly.

Thus the variable-agent exponential factor is a Lean theorem about the current
representation, not merely a code-audit observation.

The current branch additionally contains two list-level counting lemmas pending
verification in the next build:

- `programStateList.length = 2 * p.store.next`;
- each native `programSupportList` has length at most two.

The second fact is proved directly from the compiler's candidate bound, so it
is a bound on the actual list before any later `dedup`, not merely on a Finset.

### Syntax-directed used atoms

`ACGFiniteUsedAtoms.lean` is verified. GitHub Actions run `35241573817`, job
`105271054869`, built the extended module successfully and its explicit axiom
queries contain no `sorryAx`.

It proves:

- `schemaAtomList` lists exactly the strategic/silent atoms of the evaluated
  compiled schema;
- every atom of every executable minimal support lies in that list;
- `schemaAtomList.length <= schemaSize`;
- each compiled program state uses at most five such atoms, by
  `programSchema_size`.

This demonstrates that unrelated Boolean coalitions are not mathematically
needed for the local support-to-atom phase. The verified solver-facing arena has
not been replaced by this reduced representation.

## Move-volume bridge

`ACGFiniteMoveVolume.lean` is the active complexity sub-block. Its purpose is to
identify the thesis quantity `d_s` with the cardinality of complete executable
joint decisions at state `s` and `T` with their sum over the explicit state
listing.

The module defines restriction/merge maps between a full joint decision and the
pair consisting of a coalition move plus its complementary move. The first CI
attempt showed that the dependent inverse lemmas themselves compile; the only
root failure was a missing `[DecidableEq Agt]` requirement on the Fintype
instance for dependent joint-move functions in Mathlib 4.33.1. That instance
has been corrected without changing any theorem statement.

The current branch also derives, pending the next build:

- exact factorization `|Moves_A(s)| * |Moves_complement(s)| = d_s`;
- `|Moves_A(s)| <= d_s`;
- exact lengths for the explicit `Listing.moves` lists;
- `d_s >= 1` from the existing `CGS.num_moves_pos` field;
- `E.states.length <= T`.

These are counting facts for the existing finite representation; no new ATL or
CGS semantic hypothesis has been added.

## Current complexity route

The preferred route is to preserve the already verified generic arena, prove a
general bound with the explicit factor `c = 2^|Agt|`, then specialize to a
fixed agent set where `c` is constant. This avoids reopening the complete
correctness chain solely for an executable enumeration optimization.

The expected structural form for the current expanded arena is
`O(q*m + c*q*T)` for both vertices and edges. Together with `m <= T`, this gives
`O(c*q*T)`, and therefore `O(q*T)` for fixed agents. These asymptotic statements
are still targets, not yet claimed as Lean theorems.

The solver-facing adjacency constructor itself currently builds each row by
filtering `List.finRange n`, so its concrete construction runtime must be
accounted for separately from the number of graph edges. A vertex/edge count
bound must not be silently reported as an implementation runtime bound.

## Next development block

After the current move-volume/list-count CI is green, derive explicit upper
bounds for `rawVertexList` and hence `vertexList`, then connect indexed
`succRow` lengths to structural successor counts and derive an edge-count bound.
After that, specialize to fixed agents and compose the resulting `n,m` bounds
with the already verified solver and compiler cost theorems.

The exact v0.28 constants for the reduced written arena remain written-mathematics
evidence unless separately proved for that same representation; an asymptotic
bound proved for the expanded executable arena must not be reported as those
exact constants.

No change to the mathematical acceptance theorem, no weakening of hypotheses,
and no `sorry`/new axioms are authorized for that complexity work.
