import ACGFinitePipeline

/-!
Executable lookup of the concrete initial solver index.

The logical pipeline theorem only needs an index certified to decode to the
semantic initial state.  Here we make that index concrete: it is the `idxOf`
of the initial state vertex in the already verified duplicate-free
`vertexList`.  Thus the executable-facing theorem below no longer contains an
existential or a `Classical.choose` for the initial solver position.
-/
namespace ACGFiniteInitialIndex

open ATLExecutable ACGFiniteArena ACGFiniteEnumeration ACGFiniteAdjacency
open ACGFinitePipeline

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

abbrev initialVertex (p : Program P (CoalitionCode Agt)) : Vertex C p :=
  Vertex.state ((programACG decodeCoal flipCoal p).q0, C.s0)

@[simp] theorem initialVertex_mem
    (p : Program P (CoalitionCode Agt))
    (E : Listing C) (letter : S → P → Bool) :
    initialVertex C p ∈ vertexList C p E letter := by
  simp [initialVertex]

/-- Concrete executable initial index in the canonical `vertexList`. -/
def initialIndex
    (p : Program P (CoalitionCode Agt))
    (E : Listing C) (letter : S → P → Bool) :
    VertexIndex C p E letter :=
  ⟨(vertexList C p E letter).idxOf (initialVertex C p),
    List.idxOf_lt_length_iff.mpr (initialVertex_mem C p E letter)⟩

@[simp] theorem vertexAt_initialIndex
    (p : Program P (CoalitionCode Agt))
    (E : Listing C) (letter : S → P → Bool) :
    vertexAt C p E letter (initialIndex C p E letter) = initialVertex C p := by
  unfold vertexAt initialIndex
  exact List.idxOf_get (List.idxOf_lt_length_iff.mpr
    (initialVertex_mem C p E letter))

/-- Fully concrete end-to-end logical theorem for the encoded ATL front-end:
the Boolean solver bit at the executable initial index is true iff the original
ATL formula holds at the CGS initial state. -/
theorem atl_solveMask_iff_models
    (f : ATLForm P Agt)
    (E : Listing C) (letter : S → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a) :
    (BuchiSolver.Indexed.solveMask
      (adjacency C (encodedProgram f) E letter)
      (buchiVector C (encodedProgram f) E letter))
        [(initialIndex C (encodedProgram f) E letter).val] = true ↔
      models C C.s0 f := by
  apply atl_solveMask_initial_iff_models C f E letter hletter
    (initialIndex C (encodedProgram f) E letter)
  simpa [initialVertex] using
    (vertexAt_initialIndex C (encodedProgram f) E letter)

#print axioms initialVertex_mem
#print axioms vertexAt_initialIndex
#print axioms atl_solveMask_iff_models

end ACGFiniteInitialIndex
