import ACGFiniteAdjacency

/-!
Direct executable successor enumeration for the finite ACG × CGS arena.

Unlike `succRow`, which scans every solver index and tests structural
membership, these lists enumerate only structural successors.  This module is a
correctness bridge only; cost instrumentation and indexed-row construction come
later.
-/
namespace ACGFiniteDirectSuccessors

open ATLExecutable ACGFiniteMoves ACGFiniteArena ACGFiniteEnumeration

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

/-- Executable ordering of the atoms of one finite support.  The global
`atomCodeList` supplies a canonical order without converting a Finset to a
list. -/
def supportAtomList (E : Listing C) (H : Finset (ExecAtom p)) :
    List (ExecAtom p) :=
  (atomCodeList C p E).filter fun a => decide (a ∈ H)

@[simp] theorem mem_supportAtomList_iff
    (E : Listing C) (H : Finset (ExecAtom p)) (a : ExecAtom p) :
    a ∈ supportAtomList C p E H ↔ a ∈ H := by
  simp [supportAtomList]

theorem supportAtomList_nodup
    (E : Listing C) (H : Finset (ExecAtom p)) :
    (supportAtomList C p E H).Nodup := by
  exact (atomCodeList_nodup C p E).filter _

/-- Direct list of response states to a fixed box coalition move.  Duplicates
created by distinct moves with the same CGS outcome are removed. -/
def responseStateList
    (E : Listing C) (A : CoalitionCode Agt) (s : S)
    (mu : CoalitionMoveCode C A s) : List S :=
  ((E.moves (flipCoal A) s).map
    fun nu => C.tau s (combineCodes C A s mu nu)).dedup

@[simp] theorem mem_responseStateList_iff
    (E : Listing C) (A : CoalitionCode Agt) (s t : S)
    (mu : CoalitionMoveCode C A s) :
    t ∈ responseStateList C E A s mu ↔ t ∈ responseStates C A s mu := by
  constructor
  · intro ht
    have ht' := (List.mem_dedup.mp ht)
    rcases List.mem_map.mp ht' with ⟨nu, hnu, rfl⟩
    exact Finset.mem_image.mpr
      ⟨nu, mem_coalitionMoves C (flipCoal A) s nu, rfl⟩
  · intro ht
    rcases Finset.mem_image.mp ht with ⟨nu, hnu, rfl⟩
    apply List.mem_dedup.mpr
    apply List.mem_map.mpr
    exact ⟨nu, E.moves_complete (flipCoal A) s nu, rfl⟩

theorem responseStateList_nodup
    (E : Listing C) (A : CoalitionCode Agt) (s : S)
    (mu : CoalitionMoveCode C A s) :
    (responseStateList C E A s mu).Nodup :=
  List.nodup_dedup _

/-- Direct list of response states to a fixed diamond complement move. -/
def diamondResponseStateList
    (E : Listing C) (A : CoalitionCode Agt) (s : S)
    (nu : CoalitionMoveCode C (flipCoal A) s) : List S :=
  ((E.moves A s).map
    fun mu => C.tau s (combineCodes C A s mu nu)).dedup

@[simp] theorem mem_diamondResponseStateList_iff
    (E : Listing C) (A : CoalitionCode Agt) (s t : S)
    (nu : CoalitionMoveCode C (flipCoal A) s) :
    t ∈ diamondResponseStateList C E A s nu ↔
      t ∈ diamondResponseStates C A s nu := by
  constructor
  · intro ht
    have ht' := List.mem_dedup.mp ht
    rcases List.mem_map.mp ht' with ⟨mu, hmu, rfl⟩
    exact Finset.mem_image.mpr
      ⟨mu, mem_coalitionMoves C A s mu, rfl⟩
  · intro ht
    rcases Finset.mem_image.mp ht with ⟨mu, hmu, rfl⟩
    apply List.mem_dedup.mpr
    apply List.mem_map.mpr
    exact ⟨mu, E.moves_complete A s mu, rfl⟩

theorem diamondResponseStateList_nodup
    (E : Listing C) (A : CoalitionCode Agt) (s : S)
    (nu : CoalitionMoveCode C (flipCoal A) s) :
    (diamondResponseStateList C E A s nu).Nodup :=
  List.nodup_dedup _

/-- Structural successor list before a final duplicate-elimination pass. -/
def rawSuccessorList
    (E : Listing C) (letter : S → P → Bool) : Vertex C p → List (Vertex C p)
  | .state qs =>
      (programSupportList p qs.1 (letter qs.2)).map
        (fun H => Vertex.support (qs.2, H)) ++ [Vertex.bot]
  | .support sh =>
      (supportAtomList C p E sh.2).map
        (fun a => Vertex.atom (sh.1, a)) ++ [Vertex.top]
  | .atom (s, .silent q) => [Vertex.state (q, s)]
  | .atom (s, .box q A) =>
      (E.moves A s).map
        (fun mu => Vertex.boxChoice ⟨s, q, ⟨A, mu⟩⟩) ++ [Vertex.bot]
  | .atom (s, .diamond q A) =>
      (E.moves (flipCoal A) s).map
        (fun nu => Vertex.diaChoice ⟨s, q, ⟨A, nu⟩⟩) ++ [Vertex.top]
  | .boxChoice v =>
      (responseStateList C E v.2.2.1 v.1 v.2.2.2).map
        (fun t => Vertex.state (v.2.1, t)) ++ [Vertex.top]
  | .diaChoice v =>
      (diamondResponseStateList C E v.2.2.1 v.1 v.2.2.2).map
        (fun t => Vertex.state (v.2.1, t)) ++ [Vertex.bot]
  | .top => [Vertex.top]
  | .bot => [Vertex.bot]

/-- Duplicate-free direct structural successor order. -/
def successorList
    (E : Listing C) (letter : S → P → Bool) (v : Vertex C p) :
    List (Vertex C p) :=
  (rawSuccessorList C p E letter v).dedup

theorem successorList_nodup
    (E : Listing C) (letter : S → P → Bool) (v : Vertex C p) :
    (successorList C p E letter v).Nodup :=
  List.nodup_dedup _

#print axioms mem_supportAtomList_iff
#print axioms mem_responseStateList_iff
#print axioms mem_diamondResponseStateList_iff

end ACGFiniteDirectSuccessors
