import ACGFiniteStrategyTransport
import HistoricalGameDisjoint

/-!
Transport ingredients for the finite Reject winning region.

The only place where the finite memory and semantic position are not literally
related by `decodeVertex` is the support/model phase: finite memory stores one
minimal support `H`, while the semantic state may have chosen an arbitrary
satisfying model `L` containing the decoding of `H`.
-/
namespace ACGFiniteRejectTransport

open ATLExecutable ACGFiniteArena ACGFiniteEnumeration ACGFiniteAdjacency
open ACGFiniteStrategyTransport ACGExecutableTransition

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

/-- A finite move out of a support `H` remains a legal semantic move from every
larger semantic model `L` containing all decoded atoms of `H`. -/
theorem support_successor_sound_under_model
    (letter : S → P → Bool)
    (s : S) (H : Finset (ACGFiniteArena.ExecAtom p))
    (L : StrategicAtom (ProgramState p) Agt → Prop)
    (hsub : ∀ a ∈ H, L (ACGExecutableTransition.Atom.decode decodeCoal a))
    {w : Vertex C p}
    (hw : w ∈ successors C p letter (Vertex.support (s, H))) :
    acgE C (programACG decodeCoal flipCoal p)
      (.modelPos s L) (decodeVertex C p w) := by
  simp only [successors, Finset.mem_union, Finset.mem_image,
    Finset.mem_singleton] at hw
  rcases hw with ⟨a, ha, rfl⟩ | rfl
  · exact ⟨rfl, hsub a ha⟩
  · trivial

/-- Indexed form used by a finite Reject strategy at the support/model phase. -/
theorem indexed_support_move_sound_under_model
    (E : Listing C) (letter : S → P → Bool)
    {i j : VertexIndex C p E letter}
    (s : S) (H : Finset (ACGFiniteArena.ExecAtom p))
    (L : StrategicAtom (ProgramState p) Agt → Prop)
    (hi : vertexAt C p E letter i = Vertex.support (s, H))
    (hsub : ∀ a ∈ H, L (ACGExecutableTransition.Atom.decode decodeCoal a))
    (hij : (adjacency C p E letter).toArena.toArena.E i j) :
    acgE C (programACG decodeCoal flipCoal p)
      (.modelPos s L) (decodeVertex C p (vertexAt C p E letter j)) := by
  have hj : vertexAt C p E letter j ∈
      successors C p letter (vertexAt C p E letter i) :=
    (mem_toArena_succ C p E letter i j).1 hij
  rw [hi] at hj
  exact support_successor_sound_under_model C p letter s H L hsub hj

#print axioms support_successor_sound_under_model
#print axioms indexed_support_move_sound_under_model

end ACGFiniteRejectTransport
