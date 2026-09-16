import ACGFiniteArena

/-!
Executable list enumeration for the concrete finite ACG × CGS arena.

A mathematical `Fintype` packages a finite set, but turning an unordered
`Finset` into an execution order is not the representation used here.  The
solver-facing layer instead receives an explicit complete listing of CGS
states, coalition codes and local coalition-move codes.  This keeps the
numbering data executable and exposes, rather than hides, the representation
contract needed by the later `Fin n` indexing step.

This module still does NOT construct `BuchiSolver.Worklist.Adjacency n` and does
NOT prove whole-game winning-region equivalence with the full Prop-valued
semantic acceptance arena.
-/
namespace ACGFiniteEnumeration

open ATLExecutable ACGMinimalSupports ACGExecutableTransition ACGFiniteMoves
open ACGFiniteArena

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable (p : Program P (CoalitionCode Agt))

abbrev Q := ProgramState p
abbrev ExecAtom := Atom (CoalitionCode Agt) (Q p)

/-- A native ordered list containing exactly the minimal supports.  The list is
obtained by filtering the native candidate list, not by converting the output
`Finset` to a list. -/
def minimalSupportList {X : Type} [DecidableEq X] (f : PosBool X) :
    List (Finset X) :=
  (candidateList f).filter fun H => H ∈ minimalSupports f

theorem mem_minimalSupportList_iff {X : Type} [DecidableEq X]
    (f : PosBool X) (H : Finset X) :
    H ∈ minimalSupportList f ↔ H ∈ minimalSupports f := by
  constructor
  · intro h
    exact (List.mem_filter.mp h).2
  · intro h
    apply List.mem_filter.mpr
    refine ⟨?_, h⟩
    exact List.mem_toFinset.mp (Finset.mem_filter.mp h).1

/-- Native occurrence list of atoms in a positive Boolean transition. -/
def atomList {X : Type} : PosBool X → List X
  | .top | .bot => []
  | .var x => [x]
  | .and f g | .or f g => atomList f ++ atomList g

theorem mem_atomList_iff {X : Type} (f : PosBool X) (x : X) :
    x ∈ atomList f ↔ x ∈ atoms f := by
  induction f with
  | top => simp [atomList, atoms]
  | bot => simp [atomList, atoms]
  | var y => simp [atomList, atoms]
  | and f g ihf ihg => simp [atomList, atoms, ihf, ihg]
  | or f g ihf ihg => simp [atomList, atoms, ihf, ihg]

/-- Ordered program-state enumeration.  `ProgramState p` is definitionally
`Fin p.store.next × Bool`, so no finite-choice principle is needed. -/
def programStateList : List (Q p) :=
  (List.finRange p.store.next).flatMap fun i => [(i, false), (i, true)]

@[simp] theorem mem_programStateList (q : Q p) : q ∈ programStateList p := by
  rcases q with ⟨i, b⟩
  cases b <;> simp [programStateList]

/-- Ordered minimal supports for one concrete program transition. -/
def programSupportList [Fintype Agt] (q : Q p) (letter : P → Bool) :
    List (Finset (ExecAtom p)) :=
  minimalSupportList
    (evaluate (resolveRef p) letter (programSchema flipCoal p q))

@[simp] theorem mem_programSupportList_iff [Fintype Agt]
    (q : Q p) (letter : P → Bool) (H : Finset (ExecAtom p)) :
    H ∈ programSupportList p q letter ↔
      H ∈ programSupports flipCoal p q letter := by
  exact mem_minimalSupportList_iff _ _

/-- Explicit execution-order contract for a finite CGS.  Completeness is the
important semantic requirement; no ordering of the mathematical state type is
assumed. -/
structure Listing [Fintype Agt] [DecidableEq Agt] where
  states : List S
  states_nodup : states.Nodup
  states_complete : ∀ s : S, s ∈ states
  coalitions : List (CoalitionCode Agt)
  coalitions_nodup : coalitions.Nodup
  coalitions_complete : ∀ A : CoalitionCode Agt, A ∈ coalitions
  moves : (A : CoalitionCode Agt) → (s : S) → List (CoalitionMoveCode C A s)
  moves_nodup : ∀ A s, (moves A s).Nodup
  moves_complete : ∀ A s (mu : CoalitionMoveCode C A s), mu ∈ moves A s

variable [Fintype Agt] [DecidableEq Agt] [DecidableEq S]

/-- Every executable atom code.  Coalition masks are taken from the explicit
listing, while program states use their canonical native enumeration. -/
def atomCodeList (E : Listing C) : List (ExecAtom p) :=
  (programStateList p).flatMap fun q =>
    .silent q :: E.coalitions.flatMap fun A => [.box q A, .diamond q A]

@[simp] theorem mem_atomCodeList (E : Listing C) (a : ExecAtom p) :
    a ∈ atomCodeList C p E := by
  cases a with
  | silent q =>
      simp [atomCodeList, mem_programStateList]
  | box q A =>
      have hq := mem_programStateList p q
      have hA := E.coalitions_complete A
      simp [atomCodeList, hq, hA]
  | diamond q A =>
      have hq := mem_programStateList p q
      have hA := E.coalitions_complete A
      simp [atomCodeList, hq, hA]

/-- State vertices. -/
def stateVertexList (E : Listing C) : List (Vertex C p) :=
  E.states.flatMap fun s =>
    (programStateList p).map fun q => .state (q, s)

@[simp] theorem state_mem_stateVertexList (E : Listing C) (q : Q p) (s : S) :
    Vertex.state (q, s) ∈ stateVertexList C p E := by
  have hs := E.states_complete s
  have hq := mem_programStateList p q
  simp [stateVertexList, hs, hq]

/-- Minimal-support vertices for all listed CGS and program states. -/
def supportVertexList (E : Listing C) (letter : S → P → Bool) :
    List (Vertex C p) :=
  E.states.flatMap fun s =>
    (programStateList p).flatMap fun q =>
      (programSupportList p q (letter s)).map fun H => .support (s, H)

@[simp] theorem support_mem_supportVertexList (E : Listing C)
    (letter : S → P → Bool) (q : Q p) (s : S) (H : Finset (ExecAtom p))
    (hH : H ∈ programSupports flipCoal p q (letter s)) :
    Vertex.support (s, H) ∈ supportVertexList C p E letter := by
  have hs := E.states_complete s
  have hq := mem_programStateList p q
  have hHL : H ∈ programSupportList p q (letter s) :=
    (mem_programSupportList_iff p q (letter s) H).2 hH
  simp [supportVertexList, hs, hq, hHL]

/-- Atom vertices. -/
def atomVertexList (E : Listing C) : List (Vertex C p) :=
  E.states.flatMap fun s =>
    (atomCodeList C p E).map fun a => .atom (s, a)

@[simp] theorem atom_mem_atomVertexList (E : Listing C) (s : S) (a : ExecAtom p) :
    Vertex.atom (s, a) ∈ atomVertexList C p E := by
  have hs := E.states_complete s
  have ha := mem_atomCodeList C p E a
  simp [atomVertexList, hs, ha]

/-- First-player choices for box atoms. -/
def boxVertexList (E : Listing C) : List (Vertex C p) :=
  E.states.flatMap fun s =>
    (programStateList p).flatMap fun q =>
      E.coalitions.flatMap fun A =>
        (E.moves A s).map fun mu => .boxChoice ⟨s, q, ⟨A, mu⟩⟩

@[simp] theorem box_mem_boxVertexList (E : Listing C) (s : S) (q : Q p)
    (A : CoalitionCode Agt) (mu : CoalitionMoveCode C A s) :
    Vertex.boxChoice ⟨s, q, ⟨A, mu⟩⟩ ∈ boxVertexList C p E := by
  have hs := E.states_complete s
  have hq := mem_programStateList p q
  have hA := E.coalitions_complete A
  have hm := E.moves_complete A s mu
  simp [boxVertexList, hs, hq, hA, hm]

/-- First-player choices for diamond atoms use a move of the Boolean complement. -/
def diaVertexList (E : Listing C) : List (Vertex C p) :=
  E.states.flatMap fun s =>
    (programStateList p).flatMap fun q =>
      E.coalitions.flatMap fun A =>
        (E.moves (flipCoal A) s).map fun nu => .diaChoice ⟨s, q, ⟨A, nu⟩⟩

@[simp] theorem dia_mem_diaVertexList (E : Listing C) (s : S) (q : Q p)
    (A : CoalitionCode Agt) (nu : CoalitionMoveCode C (flipCoal A) s) :
    Vertex.diaChoice ⟨s, q, ⟨A, nu⟩⟩ ∈ diaVertexList C p E := by
  have hs := E.states_complete s
  have hq := mem_programStateList p q
  have hA := E.coalitions_complete A
  have hm := E.moves_complete (flipCoal A) s nu
  simp [diaVertexList, hs, hq, hA, hm]

/-- Raw concatenation before duplicate elimination. -/
def rawVertexList (E : Listing C) (letter : S → P → Bool) : List (Vertex C p) :=
  stateVertexList C p E ++ supportVertexList C p E letter ++
    atomVertexList C p E ++ boxVertexList C p E ++ diaVertexList C p E ++
    [.top, .bot]

/-- Canonical list used by the future `Fin n` layer. -/
def vertexList (E : Listing C) (letter : S → P → Bool) : List (Vertex C p) :=
  (rawVertexList C p E letter).eraseDups

theorem raw_mem_vertexList (E : Listing C) (letter : S → P → Bool)
    {v : Vertex C p} (hv : v ∈ rawVertexList C p E letter) :
    v ∈ vertexList C p E letter := by
  simpa [vertexList] using hv

@[simp] theorem state_mem_vertexList (E : Listing C) (letter : S → P → Bool)
    (q : Q p) (s : S) : Vertex.state (q, s) ∈ vertexList C p E letter := by
  apply raw_mem_vertexList C p E letter
  simp [rawVertexList, state_mem_stateVertexList]

@[simp] theorem support_mem_vertexList (E : Listing C) (letter : S → P → Bool)
    (q : Q p) (s : S) (H : Finset (ExecAtom p))
    (hH : H ∈ programSupports flipCoal p q (letter s)) :
    Vertex.support (s, H) ∈ vertexList C p E letter := by
  apply raw_mem_vertexList C p E letter
  simp [rawVertexList, support_mem_supportVertexList, hH]

@[simp] theorem atom_mem_vertexList (E : Listing C) (letter : S → P → Bool)
    (s : S) (a : ExecAtom p) :
    Vertex.atom (s, a) ∈ vertexList C p E letter := by
  apply raw_mem_vertexList C p E letter
  simp [rawVertexList, atom_mem_atomVertexList]

@[simp] theorem box_mem_vertexList (E : Listing C) (letter : S → P → Bool)
    (s : S) (q : Q p) (A : CoalitionCode Agt) (mu : CoalitionMoveCode C A s) :
    Vertex.boxChoice ⟨s, q, ⟨A, mu⟩⟩ ∈ vertexList C p E letter := by
  apply raw_mem_vertexList C p E letter
  simp [rawVertexList, box_mem_boxVertexList]

@[simp] theorem dia_mem_vertexList (E : Listing C) (letter : S → P → Bool)
    (s : S) (q : Q p) (A : CoalitionCode Agt)
    (nu : CoalitionMoveCode C (flipCoal A) s) :
    Vertex.diaChoice ⟨s, q, ⟨A, nu⟩⟩ ∈ vertexList C p E letter := by
  apply raw_mem_vertexList C p E letter
  simp [rawVertexList, dia_mem_diaVertexList]

@[simp] theorem top_mem_vertexList (E : Listing C) (letter : S → P → Bool) :
    (Vertex.top : Vertex C p) ∈ vertexList C p E letter := by
  apply raw_mem_vertexList C p E letter
  simp [rawVertexList]

@[simp] theorem bot_mem_vertexList (E : Listing C) (letter : S → P → Bool) :
    (Vertex.bot : Vertex C p) ∈ vertexList C p E letter := by
  apply raw_mem_vertexList C p E letter
  simp [rawVertexList]

theorem vertexList_nodup (E : Listing C) (letter : S → P → Bool) :
    (vertexList C p E letter).Nodup := by
  exact List.nodup_eraseDups _

/-- Every locally generated successor has an executable list index waiting for
it.  This is the list-level closure theorem used by the future adjacency rows. -/
theorem successors_mem_vertexList [Fintype S]
    (E : Listing C) (letter : S → P → Bool)
    {v w : Vertex C p} (hw : w ∈ successors C p letter v) :
    w ∈ vertexList C p E letter := by
  cases v with
  | state qs =>
      rcases qs with ⟨q, s⟩
      simp only [successors, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
      rcases hw with ⟨H, hH, rfl⟩ | rfl
      · exact support_mem_vertexList C p E letter q s H hH
      · exact bot_mem_vertexList C p E letter
  | support sh =>
      rcases sh with ⟨s, H⟩
      simp only [successors, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
      rcases hw with ⟨a, ha, rfl⟩ | rfl
      · exact atom_mem_vertexList C p E letter s a
      · exact top_mem_vertexList C p E letter
  | atom sa =>
      rcases sa with ⟨s, a⟩
      cases a with
      | silent q =>
          simp only [successors, Finset.mem_singleton] at hw
          subst w
          exact state_mem_vertexList C p E letter q s
      | box q A =>
          simp only [successors, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
          rcases hw with ⟨mu, _, rfl⟩ | rfl
          · exact box_mem_vertexList C p E letter s q A mu
          · exact bot_mem_vertexList C p E letter
      | diamond q A =>
          simp only [successors, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
          rcases hw with ⟨nu, _, rfl⟩ | rfl
          · exact dia_mem_vertexList C p E letter s q A nu
          · exact top_mem_vertexList C p E letter
  | boxChoice x =>
      rcases x with ⟨s, q, A, mu⟩
      simp only [successors, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
      rcases hw with ⟨t, _, rfl⟩ | rfl
      · exact state_mem_vertexList C p E letter q t
      · exact top_mem_vertexList C p E letter
  | diaChoice x =>
      rcases x with ⟨s, q, A, nu⟩
      simp only [successors, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
      rcases hw with ⟨t, _, rfl⟩ | rfl
      · exact state_mem_vertexList C p E letter q t
      · exact bot_mem_vertexList C p E letter
  | top =>
      simp only [successors, Finset.mem_singleton] at hw
      subst w
      exact top_mem_vertexList C p E letter
  | bot =>
      simp only [successors, Finset.mem_singleton] at hw
      subst w
      exact bot_mem_vertexList C p E letter

#print axioms mem_minimalSupportList_iff
#print axioms mem_atomList_iff
#print axioms mem_programStateList
#print axioms mem_programSupportList_iff
#print axioms mem_atomCodeList
#print axioms vertexList_nodup
#print axioms successors_mem_vertexList

end ACGFiniteEnumeration
