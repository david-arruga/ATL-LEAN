import ACGFiniteStatePruning

/-!
Infrastructure for transporting winning strategies between the solver-facing
finite arena and the full semantic ACG acceptance game.

This first sub-block only establishes the inverse lookup facts needed to keep a
finite vertex index as explicit memory while following a semantic play.  The
actual winning-strategy transport is proved later in this module.
-/
namespace ACGFiniteStrategyTransport

open ATLExecutable ACGFiniteArena ACGFiniteEnumeration ACGFiniteAdjacency

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

/-- Every vertex occurring in the concrete duplicate-free list has an actual
solver index whose decoding is exactly that vertex. -/
theorem exists_index_of_mem
    (E : Listing C) (letter : S → P → Bool)
    {v : Vertex C p} (hv : v ∈ vertexList C p E letter) :
    ∃ i : VertexIndex C p E letter, vertexAt C p E letter i = v := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hv
  exact ⟨i, hi⟩

/-- In particular every automaton/CGS state vertex has a solver index. -/
theorem state_index_exists
    (E : Listing C) (letter : S → P → Bool) (q : Q p) (s : S) :
    ∃ i : VertexIndex C p E letter,
      vertexAt C p E letter i = Vertex.state (q, s) := by
  exact exists_index_of_mem C p E letter
    (state_mem_vertexList C p E letter q s)

/-- Every executable support selected by `programSupports` has a solver index. -/
theorem support_index_exists
    (E : Listing C) (letter : S → P → Bool)
    (q : Q p) (s : S) (H : Finset (ExecAtom p))
    (hH : H ∈ programSupports flipCoal p q (letter s)) :
    ∃ i : VertexIndex C p E letter,
      vertexAt C p E letter i = Vertex.support (s, H) := by
  exact exists_index_of_mem C p E letter
    (support_mem_vertexList C p E letter q s H hH)

#print axioms exists_index_of_mem
#print axioms state_index_exists
#print axioms support_index_exists

end ACGFiniteStrategyTransport
