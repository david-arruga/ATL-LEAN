import ACGFiniteAdjacency
import ACGFiniteMoveVolume

/-!
Local edge-count bridges for the solver-facing finite arena.

This file does not yet sum all adjacency rows.  It connects one indexed solver
row to the structural successor Finset and bounds the response-state Finsets by
the corresponding encoded move spaces.  These are the local ingredients needed
for the global edge-volume proof.
-/
namespace ACGFiniteEdgeLocal

open ATLExecutable ACGFiniteMoves ACGFiniteArena ACGFiniteEnumeration
open ACGFiniteAdjacency ACGFiniteMoveVolume

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

/-- Structural outgoing degree before indexing. -/
def outDegree (letter : S → P → Bool) (v : Vertex C p) : Nat :=
  (successors C p letter v).card

/-- Because `vertexList` is duplicate-free, decoding solver indices is
injective. -/
theorem vertexAt_injective (E : Listing C) (letter : S → P → Bool) :
    Function.Injective (vertexAt C p E letter) := by
  intro i j hij
  change (vertexList C p E letter).get i =
    (vertexList C p E letter).get j at hij
  exact (List.Nodup.get_inj_iff (vertexList_nodup C p E letter)).mp hij

/-- Every concrete indexed successor row injects into the corresponding
structural successor Finset.  Surjectivity is not needed for the complexity
upper bound. -/
theorem succRow_length_le_outDegree
    (E : Listing C) (letter : S → P → Bool)
    (i : VertexIndex C p E letter) :
    (succRow C p E letter i).length ≤
      outDegree C p letter (vertexAt C p E letter i) := by
  let r : Finset (VertexIndex C p E letter) :=
    (succRow C p E letter i).toFinset
  let t : Finset (Vertex C p) :=
    successors C p letter (vertexAt C p E letter i)
  have hmaps : Set.MapsTo (vertexAt C p E letter) (r : Set _) (t : Set _) := by
    intro j hj
    have hjlist : j ∈ succRow C p E letter i := by
      exact List.mem_toFinset.mp hj
    exact (mem_succRow C p E letter i j).1 hjlist
  have hinj : (r : Set _).InjOn (vertexAt C p E letter) :=
    (vertexAt_injective C p E letter).injOn
  have hcard : r.card ≤ t.card :=
    Finset.card_le_card_of_injOn (vertexAt C p E letter) hmaps hinj
  calc
    (succRow C p E letter i).length = r.card := by
      exact (List.toFinset_card_of_nodup
        (succRow_nodup C p E letter i)).symm
    _ ≤ t.card := hcard
    _ = outDegree C p letter (vertexAt C p E letter i) := rfl

/-- A fixed coalition move has no more distinct response states than encoded
complement moves.  Different responses may collapse to the same CGS state. -/
theorem responseStates_card_le
    (A : CoalitionCode Agt) (s : S) (mu : CoalitionMoveCode C A s) :
    (responseStates C A s mu).card ≤ coalitionMoveCount C (flipCoal A) s := by
  calc
    (responseStates C A s mu).card
        ≤ (coalitionMoves C (flipCoal A) s).card := Finset.card_image_le
    _ = Fintype.card (CoalitionMoveCode C (flipCoal A) s) := by
      simp [coalitionMoves]
    _ = coalitionMoveCount C (flipCoal A) s := rfl

/-- Diamond responses satisfy the symmetric bound by coalition moves. -/
theorem diamondResponseStates_card_le
    (A : CoalitionCode Agt) (s : S)
    (nu : CoalitionMoveCode C (flipCoal A) s) :
    (diamondResponseStates C A s nu).card ≤ coalitionMoveCount C A s := by
  calc
    (diamondResponseStates C A s nu).card
        ≤ (coalitionMoves C A s).card := Finset.card_image_le
    _ = Fintype.card (CoalitionMoveCode C A s) := by
      simp [coalitionMoves]
    _ = coalitionMoveCount C A s := rfl

#print axioms vertexAt_injective
#print axioms succRow_length_le_outDegree
#print axioms responseStates_card_le
#print axioms diamondResponseStates_card_le

end ACGFiniteEdgeLocal
