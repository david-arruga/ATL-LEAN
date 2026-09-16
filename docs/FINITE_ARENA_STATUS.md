# Finite ACG × CGS arena construction status

Date: 16 September 2026. Branch: `codex/lean-baseline`.

This file records the in-progress finite-arena construction that follows the
verified indexed Büchi solver. It supplements `FORMALIZATION_STATUS.md`; it does
not replace the historical or global status records. The arena is NOT yet
connected end-to-end to the indexed solver and no executable ATL + CGS ->
YES/NO theorem is claimed here.

## Sub-block 1: minimal supports and executable transitions

Verified code/config commit: `0260ef88d6249e8cb7e4960cfeb2afcfed3fc1e3`.
GitHub Actions run `35092555539`, job `104782071897`: success.

Files in repository root:
- `ACGMinimalSupports.lean`
- `ACGExecutableTransition.lean`

Closed results:
- exact enumeration of all inclusion-minimal satisfying supports of a positive
  Boolean transition (`mem_minimalSupports_iff`, `eval_iff_minimalSupport`);
- executable instantiation of compiled symbolic transitions, with destinations
  resolved before support minimisation;
- direct connection of `programSupports` to the existing `programACG` delta;
- faithful Boolean coalition decoding for the compiler-native representation;
- for compiler-emitted transitions, at most two minimal supports and support
  cardinality at most two.

These are local transition/support results. They do not transport whole-game
winning strategies by themselves and are not a runtime bound for the arena.

## Sub-block 2: exact finite coalition-move enumeration

New root file: `ACGFiniteMoves.lean`, added to `lakefile.toml`.
Verified code/config commit: `f109850d7f2293e6359a7fcc6759c141f146236a`.
GitHub Actions run `35096336097`, job `104794491868`: success.
Lean 4.33.1, Mathlib v4.33.1. The log records
`Built ACGFiniteMoves (3.9s)` and `Build completed successfully (784 jobs)`.
Previous modules reused the GitHub/Lake cache; this is not claimed as a clean
rebuild of every dependency.

### Representation and exactness

`LocalMoveCode` uses zero-based `Fin (num_moves a s)` values while the existing
semantic `Move` is 1-based. `decodeLocal` and `encodeLocal` are proved inverse.

`CoalitionMoveCode A s` stores one local move exactly for each agent whose
Boolean coalition bit is true. `decodeCoalition` / `encodeCoalition` are inverse
to the existing semantic `CoalitionMove C (decodeCoal A) s`.

Complementary moves are represented with `flipCoal A`. `decodeComplement` and
`encodeComplement` bridge explicitly to the exact predicate
`fun a => not (decodeCoal A a)` consumed by the existing `combineMoves`; no
silent identification of Boolean and Prop complements is assumed.

With `[Fintype Agt] [DecidableEq Agt]`, `coalitionMoves` is an executable
`Finset.univ` enumeration. `coalitionMoves_semantic_exact` and
`complementMoves_semantic_exact` prove that every semantic move has exactly one
enumerated code. This is an exact enumeration theorem, not merely finiteness.

### Outcomes and strategic order

`combineCodes_eq_combineMoves` proves that the executable combination is the
same joint decision as the existing semantic operation.

`responseStates` enumerates the successor states after a fixed coalition move
and all complementary replies. `mem_responseStates_iff` identifies membership
exactly with the existing `moveOutcome` relation. This is the response relation
needed after a `box` choice.

`diamondResponseStates` fixes the complementary move first and enumerates all
coalition responses. `mem_diamondResponseStates_iff` identifies it exactly with
the existing complementary `moveOutcome`. Thus the finite representation keeps
the required order: box = coalition choice then all complement responses;
diamond = complement choice then coalition response. No response is moved
outside its quantifier dependency.

### Verification and axioms

The final build contains eleven explicit `#print axioms` queries:
`decode_encode_local`, `encode_decode_local`, `decode_encode_coalition`,
`encode_decode_coalition`, `decode_encode_complement`,
`encode_decode_complement`, `coalitionMoves_semantic_exact`,
`complementMoves_semantic_exact`, `combineCodes_eq_combineMoves`,
`mem_responseStates_iff`, and `mem_diamondResponseStates_iff`.

All reported dependencies are contained in
`[propext, Classical.choice, Quot.sound]`; the six encode/decode inverse results
need only `[propext, Quot.sound]`. No final query contains `sorryAx`; no `sorry`
or new mathematical axiom was introduced.

Two small concrete enumeration regressions on a two-agent/two-move CGS are also
checked by `decide`. They supplement rather than replace the universal proofs.
Historical warnings in older modules remain. The final log reports no warning
for `ACGFiniteMoves.lean`. The workflow auto-configuration skipped independent
`lake test`, `lake lint`, external Lean checkers and the separate `axiom-audit`;
the axiom statement above refers to the explicit `#print axioms` outputs.

Several intermediate CI attempts failed while dependent Boolean/Prop complement
transports were being elaborated. Those failed builds are not evidence of final
verification. The final theorem was proved directly against `moveOutcome`, and
no theorem statement, algorithmic meaning, or semantic scope was weakened to
make the build pass.

## Sub-block 3: concrete finite executable arena universe and local soundness

New root file: `ACGFiniteArena.lean`, included in the default Lake targets.
Verified code/config commit: `23c400ad007847b903e019d848b2bc8197781d25`.
GitHub Actions run `35109611352`, job `104839580327`: success.
Lean 4.33.1, Mathlib v4.33.1. The log records
`Built ACGFiniteArena (4.2s)` and `Build completed successfully (786 jobs)`.
Dependencies before the new module reused the GitHub/Lake cache; this is not
claimed as a clean rebuild of every dependency.

### Executable vertices and concrete universe

The semantic acceptance game admits arbitrary Prop-valued `modelPos` predicates,
which are not an executable enumeration domain. The finite arena therefore uses
one exact finite minimal support from `programSupports` as the executable
replacement at that phase. This restriction is local to the executable arena;
it is not silently asserted to be definitionally identical to the full semantic
vertex type.

`Vertex` contains:
- automaton/CGS state positions;
- minimal-support positions;
- strategic-atom positions;
- encoded `box` coalition choices;
- encoded `diamond` complementary choices;
- top and bottom surrender sinks.

Equality of vertices is decidable constructively by exhaustive constructor
analysis and the already executable equality procedures for the payloads. The
final implementation does not use `Fintype.ofFinite`, `Classical.decEq`, or a
Prop-valued equality oracle to construct the vertex collections.

For a concrete Boolean CGS labelling `letter`, `vertices C p letter` is a finite
`Finset` assembled from the actual program states, CGS states, exact minimal
supports, strategic atoms, legal encoded moves, and the two sinks. It is a
concrete universe for this input, not a declaration that every semantic
Prop-valued model vertex has been enumerated.

### Successor closure, totality, and semantic correspondence

`successors` gives executable local successors for every vertex phase. The sinks
are explicit self-loops; surrender edges keep every row nonempty.

`successors_closed` proves that every enumerated successor belongs to the
concrete `vertices` universe. `successors_nonempty` proves that every executable
vertex has at least one successor.

`ownerAcc_correct` proves that the executable owner bit agrees with the existing
semantic `acgArena` owner after `decodeVertex`. `buchiBit_correct` proves the
same for the Büchi predicate.

Assuming the Boolean input labelling satisfies
`letter s a = true <-> C.labeling s a`, `successor_sound` proves that every
executable edge decodes to an actual semantic `acgE` edge. This is local edge
soundness. It is deliberately not yet claimed as whole-game equivalence or
winning-region preservation.

`silent_successors` proves explicitly that a silent atom changes only the
automaton state: the CGS state `s` is preserved exactly.

### Verification, axioms, and limits

The final build contains six explicit `#print axioms` queries:
`successors_closed`, `successors_nonempty`, `ownerAcc_correct`,
`buchiBit_correct`, `successor_sound`, and `silent_successors`.

All six reported dependencies are contained in
`[propext, Classical.choice, Quot.sound]`. No final query contains `sorryAx`,
and no `sorry` or new mathematical axiom was introduced. Earlier failed CI
attempts displayed temporary `sorryAx` dependencies because a failing
`DecidableEq Vertex` declaration prevented downstream declarations from being
fully elaborated; those failed attempts are not evidence for the verified
checkpoint.

The final module has one minor whitespace/style warning after the `#print axioms`
block. Independent `lake test`, `lake lint`, external Lean checkers, nanoda, and
the separate workflow axiom-audit were not run by auto-configuration. The
claims above rely on the successful default `lake build` and the explicit axiom
queries.

This sub-block does NOT yet prove:
- that every strategically relevant edge of the full semantic game is represented
  by the restricted minimal-support arena in the sense needed for winning-region
  equivalence;
- that the concrete vertices have been numbered by `Fin n`;
- that a `BuchiSolver.Worklist.Adjacency n` has been produced;
- that the initial vertex or Büchi mask has been connected to `solveMask`;
- an arena-construction cost bound in Lean;
- the final executable ATL + finite CGS -> YES/NO theorem.

## Conservation and next obligation

`main`, the Python repository, `MAIN_REVISADO.tex`, and the recovered thesis ZIP
remain unchanged in these sub-blocks. Existing solver and compiler modules are
not replaced.

Next concrete obligation: give the concrete finite vertex universe an executable
numbering, construct the solver-facing `BuchiSolver.Worklist.Adjacency n` with
its duplicate-free total successor rows and owner vector, and prove decoding of
those indexed rows back to the verified executable arena. This numbering must
not be fabricated through classical finiteness or the previously problematic
noncomputable `Finset.toList` route.

After the indexed adjacency exists, prove the missing global minimal-support
strategy transport / winning-region equivalence with the full semantic
acceptance game, establish initial-vertex and Büchi-mask correspondence, and
connect the initial index to `solveMask`. Only then can the executable ATL +
finite CGS -> YES/NO composition be closed.
