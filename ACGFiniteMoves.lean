import ACGExecutableTransition

/-!
Executable finite move codes for the ACG × CGS arena.

For a Boolean coalition mask A, a coalition move stores exactly one zero-based
local move for each agent whose bit is true. The decoded object is the existing
semantic `CoalitionMove C (decodeCoal A) s`; no alternative game semantics is
introduced. Complementary moves use `flipCoal A` with an explicit bridge to
`complement (decodeCoal A)`.

This module closes move enumeration and local outcome enumeration only. It does
not yet allocate the whole acceptance arena or call the Büchi solver.
-/
namespace ACGFiniteMoves

open ATLExecutable

variable {P Agt S : Type} (C : CGS P Agt S)

/-- Zero-based executable code for one legal local move. -/
abbrev LocalMoveCode (a : Agt) (s : S) := Fin (C.num_moves a s)

/-- Decode zero-based local code to the thesis' 1-based semantic move. -/
def decodeLocal (a : Agt) (s : S) (m : LocalMoveCode C a s) :
    Move Agt S C.num_moves a s :=
  ⟨m.val + 1, Nat.succ_le_succ (Nat.zero_le _), by omega⟩

/-- Every semantic move has a canonical zero-based code. -/
def encodeLocal (a : Agt) (s : S) (m : Move Agt S C.num_moves a s) :
    LocalMoveCode C a s :=
  ⟨m.val - 1, by
    have hp : 0 < m.val := lt_of_lt_of_le Nat.zero_lt_one m.property.1
    exact (Nat.sub_lt hp Nat.zero_lt_one).trans_le m.property.2⟩

@[simp] theorem decode_encode_local (a : Agt) (s : S)
    (m : Move Agt S C.num_moves a s) :
    decodeLocal C a s (encodeLocal C a s m) = m := by
  apply Subtype.ext
  change (m.val - 1) + 1 = m.val
  exact Nat.sub_add_cancel m.property.1

@[simp] theorem encode_decode_local (a : Agt) (s : S)
    (m : LocalMoveCode C a s) :
    encodeLocal C a s (decodeLocal C a s m) = m := by
  apply Fin.ext
  change (m.val + 1) - 1 = m.val
  omega

/-- A move code contains data ONLY for agents selected by the Boolean mask. -/
abbrev CoalitionMoveCode (A : CoalitionCode Agt) (s : S) :=
  ∀ a : {a : Agt // A a = true}, LocalMoveCode C a.1 s

/-- Exact semantic interpretation of a coalition move code. -/
def decodeCoalition (A : CoalitionCode Agt) (s : S)
    (mu : CoalitionMoveCode C A s) : CoalitionMove C (decodeCoal A) s :=
  fun a ha => decodeLocal C a s (mu ⟨a, ha⟩)

/-- Canonical code of an existing semantic coalition move. -/
def encodeCoalition (A : CoalitionCode Agt) (s : S)
    (mu : CoalitionMove C (decodeCoal A) s) : CoalitionMoveCode C A s :=
  fun a => encodeLocal C a.1 s (mu a.1 a.2)

@[simp] theorem decode_encode_coalition (A : CoalitionCode Agt) (s : S)
    (mu : CoalitionMove C (decodeCoal A) s) :
    decodeCoalition C A s (encodeCoalition C A s mu) = mu := by
  funext a ha
  exact decode_encode_local C a s (mu a ha)

@[simp] theorem encode_decode_coalition (A : CoalitionCode Agt) (s : S)
    (mu : CoalitionMoveCode C A s) :
    encodeCoalition C A s (decodeCoalition C A s mu) = mu := by
  funext a
  exact encode_decode_local C a.1 s (mu a)

/-- Move codes are equivalent to the semantic coalition moves already used
throughout ATL/ACG correctness. -/
def coalitionMoveEquiv (A : CoalitionCode Agt) (s : S) :
    CoalitionMoveCode C A s ≃ CoalitionMove C (decodeCoal A) s where
  toFun := decodeCoalition C A s
  invFun := encodeCoalition C A s
  left_inv := encode_decode_coalition C A s
  right_inv := decode_encode_coalition C A s

/-- Decode a move for `flipCoal A` directly at the semantic complement type.
The proof conversion is erased; the stored move data are unchanged. -/
def decodeComplement (A : CoalitionCode Agt) (s : S)
    (nu : CoalitionMoveCode C (flipCoal A) s) :
    CoalitionMove C (complement (decodeCoal A)) s :=
  fun a ha => decodeLocal C a s (nu ⟨a, by
    cases hA : A a with
    | false => simp [flipCoal, hA]
    | true => simp [decodeCoal, complement, hA] at ha⟩)

/-- Encode an existing semantic complementary move using the flipped mask. -/
def encodeComplement (A : CoalitionCode Agt) (s : S)
    (nu : CoalitionMove C (complement (decodeCoal A)) s) :
    CoalitionMoveCode C (flipCoal A) s :=
  fun a => encodeLocal C a.1 s (nu a.1 (by
    cases hA : A a.1 with
    | false => simp [decodeCoal, complement, hA]
    | true => simp [flipCoal, hA] at a.2))

@[simp] theorem decode_encode_complement (A : CoalitionCode Agt) (s : S)
    (nu : CoalitionMove C (complement (decodeCoal A)) s) :
    decodeComplement C A s (encodeComplement C A s nu) = nu := by
  funext a ha
  exact decode_encode_local C a s (nu a ha)

@[simp] theorem encode_decode_complement (A : CoalitionCode Agt) (s : S)
    (nu : CoalitionMoveCode C (flipCoal A) s) :
    encodeComplement C A s (decodeComplement C A s nu) = nu := by
  funext a
  exact encode_decode_local C a.1 s (nu a)

/-- With explicit finite/equality structures for agents, the code type is
constructively enumerable; no `Fintype.ofFinite` is used here. -/
instance coalitionMoveCodeFintype [Fintype Agt] [DecidableEq Agt]
    (A : CoalitionCode Agt) (s : S) : Fintype (CoalitionMoveCode C A s) := by
  unfold CoalitionMoveCode LocalMoveCode
  infer_instance

instance coalitionMoveCodeDecidableEq [Fintype Agt] [DecidableEq Agt]
    (A : CoalitionCode Agt) (s : S) : DecidableEq (CoalitionMoveCode C A s) := by
  infer_instance

/-- Enumeration used by the finite arena constructor. -/
def coalitionMoves [Fintype Agt] [DecidableEq Agt]
    (A : CoalitionCode Agt) (s : S) : Finset (CoalitionMoveCode C A s) := Finset.univ

@[simp] theorem mem_coalitionMoves [Fintype Agt] [DecidableEq Agt]
    (A : CoalitionCode Agt) (s : S) (mu : CoalitionMoveCode C A s) :
    mu ∈ coalitionMoves C A s := by
  simp [coalitionMoves]

/-- Every semantic coalition move is represented by exactly one enumerated code. -/
theorem coalitionMoves_semantic_exact [Fintype Agt] [DecidableEq Agt]
    (A : CoalitionCode Agt) (s : S) (mu : CoalitionMove C (decodeCoal A) s) :
    ∃! code, code ∈ coalitionMoves C A s ∧ decodeCoalition C A s code = mu := by
  refine ⟨encodeCoalition C A s mu, ?_, ?_⟩
  · exact ⟨mem_coalitionMoves C A s _, decode_encode_coalition C A s mu⟩
  · intro code h
    apply (coalitionMoveEquiv C A s).injective
    simpa using h.2

/-- Every semantic complementary move is likewise represented exactly once. -/
theorem complementMoves_semantic_exact [Fintype Agt] [DecidableEq Agt]
    (A : CoalitionCode Agt) (s : S)
    (nu : CoalitionMove C (complement (decodeCoal A)) s) :
    ∃! code, code ∈ coalitionMoves C (flipCoal A) s ∧ decodeComplement C A s code = nu := by
  refine ⟨encodeComplement C A s nu, ?_, ?_⟩
  · exact ⟨mem_coalitionMoves C (flipCoal A) s _, decode_encode_complement C A s nu⟩
  · intro code h
    have := congrArg (encodeComplement C A s) h.2
    simpa using this

/-- Computable combination of a coalition code and a complementary code.
The Boolean test replaces the noncomputable Prop test in `combineMoves`. -/
def combineCodes (A : CoalitionCode Agt) (s : S)
    (mu : CoalitionMoveCode C A s)
    (nu : CoalitionMoveCode C (flipCoal A) s) : JointDecision Agt S C.num_moves s :=
  fun a => if h : A a = true then
    decodeLocal C a s (mu ⟨a, h⟩)
  else
    decodeLocal C a s (nu ⟨a, by
      cases hA : A a with
      | false => simp [flipCoal, hA]
      | true => exact False.elim (h hA)⟩)

/-- The executable combination is extensionally the existing semantic one. -/
theorem combineCodes_eq_combineMoves (A : CoalitionCode Agt) (s : S)
    (mu : CoalitionMoveCode C A s)
    (nu : CoalitionMoveCode C (flipCoal A) s) :
    combineCodes C A s mu nu =
      combineMoves C (decodeCoal A) s
        (decodeCoalition C A s mu) (decodeComplement C A s nu) := by
  funext a
  by_cases h : A a = true
  · simp [combineCodes, combineMoves, decodeCoalition, decodeCoal, h]
  · cases hA : A a with
    | false =>
        simp [combineCodes, combineMoves, decodeComplement, decodeCoal, complement, flipCoal, hA]
    | true => exact False.elim (h hA)

/-- All possible successor states against a fixed coalition choice. Duplicated
outcomes are collapsed, as required by graph adjacency rather than move labels. -/
def responseStates [Fintype Agt] [DecidableEq Agt] [DecidableEq S]
    (A : CoalitionCode Agt) (s : S) (mu : CoalitionMoveCode C A s) : Finset S :=
  (coalitionMoves C (flipCoal A) s).image fun nu => C.tau s (combineCodes C A s mu nu)

/-- Exact correspondence with the existing `moveOutcome` semantics. -/
theorem mem_responseStates_iff [Fintype Agt] [DecidableEq Agt] [DecidableEq S]
    (A : CoalitionCode Agt) (s t : S) (mu : CoalitionMoveCode C A s) :
    t ∈ responseStates C A s mu ↔
      moveOutcome C (decodeCoal A) s (decodeCoalition C A s mu) t := by
  rw [moveOutcome_iff_complement]
  constructor
  · intro ht
    obtain ⟨nu, _, hnu⟩ := Finset.mem_image.mp ht
    refine ⟨decodeComplement C A s nu, ?_⟩
    rw [← combineCodes_eq_combineMoves C A s mu nu]
    exact hnu
  · rintro ⟨nu, hnu⟩
    let code := encodeComplement C A s nu
    apply Finset.mem_image.mpr
    refine ⟨code, mem_coalitionMoves C (flipCoal A) s code, ?_⟩
    change C.tau s (combineCodes C A s mu code) = t
    rw [combineCodes_eq_combineMoves, decode_encode_complement]
    exact hnu

/-- Responses after a fixed complementary choice: this is the quantifier order
used by diamond, with the coalition response allowed to depend on that choice. -/
def diamondResponseStates [Fintype Agt] [DecidableEq Agt] [DecidableEq S]
    (A : CoalitionCode Agt) (s : S) (nu : CoalitionMoveCode C (flipCoal A) s) : Finset S :=
  (coalitionMoves C A s).image fun mu => C.tau s (combineCodes C A s mu nu)

/-- Exact semantic relation for the second half of a diamond round. -/
theorem mem_diamondResponseStates_iff [Fintype Agt] [DecidableEq Agt] [DecidableEq S]
    (A : CoalitionCode Agt) (s t : S) (nu : CoalitionMoveCode C (flipCoal A) s) :
    t ∈ diamondResponseStates C A s nu ↔
      moveOutcome C (complement (decodeCoal A)) s (decodeComplement C A s nu) t := by
  rw [complementOutcome_iff_combine]
  constructor
  · intro ht
    obtain ⟨mu, _, hmu⟩ := Finset.mem_image.mp ht
    refine ⟨decodeCoalition C A s mu, ?_⟩
    rw [← combineCodes_eq_combineMoves C A s mu nu]
    exact hmu
  · rintro ⟨mu, hmu⟩
    let code := encodeCoalition C A s mu
    apply Finset.mem_image.mpr
    refine ⟨code, mem_coalitionMoves C A s code, ?_⟩
    change C.tau s (combineCodes C A s code nu) = t
    rw [combineCodes_eq_combineMoves, decode_encode_coalition]
    exact hmu

namespace Regression

inductive Ag | left | right deriving DecidableEq, Repr
inductive St | s0 | s1 deriving DecidableEq, Repr

instance : Fintype Ag where
  elems := {.left, .right}
  complete := by intro a; cases a <;> simp

def moves : Ag → St → Nat := fun _ _ => 2

def tiny : CGS Unit Ag St where
  s0 := .s0
  labeling := fun _ _ => False
  num_moves := moves
  num_moves_pos := by intro a s; cases a <;> cases s <;> decide
  tau := fun _ d => if (d .left).val = (d .right).val then .s0 else .s1


def coalLeft : CoalitionCode Ag := fun a => match a with | .left => true | .right => false

example : (coalitionMoves tiny coalLeft .s0).card = 2 := by decide
example : (coalitionMoves tiny (flipCoal coalLeft) .s0).card = 2 := by decide
example : (responseStates tiny coalLeft .s0
    (fun _ => ⟨0, by simp [moves]⟩)).card = 2 := by decide
example : (diamondResponseStates tiny coalLeft .s0
    (fun _ => ⟨0, by simp [moves]⟩)).card = 2 := by decide

end Regression

#print axioms decode_encode_local
#print axioms encode_decode_local
#print axioms decode_encode_coalition
#print axioms encode_decode_coalition
#print axioms decode_encode_complement
#print axioms encode_decode_complement
#print axioms coalitionMoves_semantic_exact
#print axioms complementMoves_semantic_exact
#print axioms combineCodes_eq_combineMoves
#print axioms mem_responseStates_iff
#print axioms mem_diamondResponseStates_iff

end ACGFiniteMoves
