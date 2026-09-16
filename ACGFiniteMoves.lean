import ACGExecutableTransition

/-!
Executable finite move codes for the ACG × CGS arena.

For a Boolean coalition mask A, a coalition move stores exactly one zero-based
local move for each agent whose bit is true. The decoded object is the existing
semantic `CoalitionMove C (decodeCoal A) s`; no alternative game semantics is
introduced. Complementary moves use `flipCoal A`.

This module closes move enumeration and outcome enumeration only. It does not
yet allocate the whole acceptance arena or call the Büchi solver.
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
  ⟨m.val - 1, by omega⟩

@[simp] theorem decode_encode_local (a : Agt) (s : S)
    (m : Move Agt S C.num_moves a s) :
    decodeLocal C a s (encodeLocal C a s m) = m := by
  apply Subtype.ext
  simp [decodeLocal, encodeLocal]
  omega

@[simp] theorem encode_decode_local (a : Agt) (s : S)
    (m : LocalMoveCode C a s) :
    encodeLocal C a s (decodeLocal C a s m) = m := by
  apply Fin.ext
  simp [decodeLocal, encodeLocal]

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

/-- With finitely many agents, the executable code type is genuinely finite and
enumerable; no `Fintype.ofFinite` or classical enumeration is used here. -/
instance coalitionMoveCodeFintype [Fintype Agt] (A : CoalitionCode Agt) (s : S) :
    Fintype (CoalitionMoveCode C A s) := by
  unfold CoalitionMoveCode LocalMoveCode
  infer_instance

instance coalitionMoveCodeDecidableEq [Fintype Agt] (A : CoalitionCode Agt) (s : S) :
    DecidableEq (CoalitionMoveCode C A s) := by
  infer_instance

/-- Enumeration used by the finite arena constructor. -/
def coalitionMoves [Fintype Agt] (A : CoalitionCode Agt) (s : S) :
    Finset (CoalitionMoveCode C A s) := Finset.univ

@[simp] theorem mem_coalitionMoves [Fintype Agt] (A : CoalitionCode Agt) (s : S)
    (mu : CoalitionMoveCode C A s) : mu ∈ coalitionMoves C A s := by
  simp [coalitionMoves]

/-- Every semantic coalition move is represented by exactly one enumerated code. -/
theorem coalitionMoves_semantic_exact [Fintype Agt] (A : CoalitionCode Agt) (s : S)
    (mu : CoalitionMove C (decodeCoal A) s) :
    ∃! code ∈ coalitionMoves C A s, decodeCoalition C A s code = mu := by
  refine ⟨encodeCoalition C A s mu, mem_coalitionMoves C A s _, ?_, ?_⟩
  · exact decode_encode_coalition C A s mu
  · intro code _ h
    apply (coalitionMoveEquiv C A s).injective
    simpa using h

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

/-- The executable combination is extensionally the existing semantic
combination under Boolean coalition decoding. -/
theorem combineCodes_eq_combineMoves (A : CoalitionCode Agt) (s : S)
    (mu : CoalitionMoveCode C A s)
    (nu : CoalitionMoveCode C (flipCoal A) s) :
    combineCodes C A s mu nu =
      combineMoves C (decodeCoal A) s
        (decodeCoalition C A s mu) (decodeCoalition C (flipCoal A) s nu) := by
  funext a
  by_cases h : A a = true
  · simp [combineCodes, combineMoves, decodeCoalition, decodeCoal, h]
  · cases hA : A a with
    | false =>
        simp [combineCodes, combineMoves, decodeCoalition, decodeCoal, flipCoal, hA]
    | true => exact False.elim (h hA)

/-- All possible successor states against a fixed coalition choice. Duplicated
outcomes are collapsed, as required by graph adjacency rather than move labels. -/
def responseStates [Fintype Agt] [DecidableEq S]
    (A : CoalitionCode Agt) (s : S) (mu : CoalitionMoveCode C A s) : Finset S :=
  (coalitionMoves C (flipCoal A) s).image fun nu => C.tau s (combineCodes C A s mu nu)

/-- Exact correspondence with the existing `moveOutcome` semantics. -/
theorem mem_responseStates_iff [Fintype Agt] [DecidableEq S]
    (A : CoalitionCode Agt) (s t : S) (mu : CoalitionMoveCode C A s) :
    t ∈ responseStates C A s mu ↔
      moveOutcome C (decodeCoal A) s (decodeCoalition C A s mu) t := by
  rw [moveOutcome_iff_complement]
  constructor
  · intro ht
    obtain ⟨nu, _, hnu⟩ := Finset.mem_image.mp ht
    refine ⟨decodeCoalition C (flipCoal A) s nu, ?_⟩
    rw [← combineCodes_eq_combineMoves C A s mu nu]
    exact hnu.symm
  · rintro ⟨nu, hnu⟩
    let code := encodeCoalition C (flipCoal A) s nu
    apply Finset.mem_image.mpr
    refine ⟨code, mem_coalitionMoves C (flipCoal A) s code, ?_⟩
    change C.tau s (combineCodes C A s mu code) = t
    rw [combineCodes_eq_combineMoves, decode_encode_coalition]
    exact hnu

/-- The dual response relation used after a fixed complementary choice. -/
def coalitionResponseStates [Fintype Agt] [DecidableEq S]
    (A : CoalitionCode Agt) (s : S) (nu : CoalitionMoveCode C (flipCoal A) s) : Finset S :=
  (coalitionMoves C A s).image fun mu => C.tau s (combineCodes C A s mu nu)

/-- This is exactly the semantic outcome relation of the complementary
coalition, hence matches the diamond response order. -/
theorem mem_coalitionResponseStates_iff [Fintype Agt] [DecidableEq S]
    (A : CoalitionCode Agt) (s t : S) (nu : CoalitionMoveCode C (flipCoal A) s) :
    t ∈ coalitionResponseStates C A s nu ↔
      moveOutcome C (decodeCoal (flipCoal A)) s
        (decodeCoalition C (flipCoal A) s nu) t := by
  rw [moveOutcome_iff_complement]
  constructor
  · intro ht
    obtain ⟨mu, _, hmu⟩ := Finset.mem_image.mp ht
    refine ⟨decodeCoalition C A s mu, ?_⟩
    have hc : complement (decodeCoal (flipCoal A)) = decodeCoal A := by
      rw [flipCoal_correct]
      simp [complement]
    rw [hc]
    change C.tau s
      (combineMoves C (decodeCoal (flipCoal A)) s
        (decodeCoalition C (flipCoal A) s nu) (decodeCoalition C A s mu)) = t
    have hs := combineCodes_eq_combineMoves C A s mu nu
    rw [← hmu]
    rw [hs]
    apply congrArg (C.tau s)
    funext a
    cases hA : A a <;> simp [combineMoves, decodeCoal, flipCoal, hA]
  · rintro ⟨mu, hmu⟩
    have hc : complement (decodeCoal (flipCoal A)) = decodeCoal A := by
      rw [flipCoal_correct]
      simp [complement]
    rw [hc] at mu hmu
    let code := encodeCoalition C A s mu
    apply Finset.mem_image.mpr
    refine ⟨code, mem_coalitionMoves C A s code, ?_⟩
    change C.tau s (combineCodes C A s code nu) = t
    rw [combineCodes_eq_combineMoves, decode_encode_coalition]
    have hs :
        combineMoves C (decodeCoal A) s mu (decodeCoalition C (flipCoal A) s nu) =
        combineMoves C (decodeCoal (flipCoal A)) s
          (decodeCoalition C (flipCoal A) s nu) mu := by
      funext a
      cases hA : A a <;> simp [combineMoves, decodeCoal, flipCoal, hA]
    rw [hs]
    exact hmu

namespace Regression

inductive Ag | a | b deriving DecidableEq, Fintype, Repr
inductive St | s0 | s1 deriving DecidableEq, Fintype, Repr

def moves : Ag → St → Nat := fun _ _ => 2

def tiny : CGS Unit Ag St where
  s0 := .s0
  labeling := fun _ _ => False
  num_moves := moves
  num_moves_pos := by intro a s; cases a <;> cases s <;> decide
  tau := fun _ d => if (d .a).val = (d .b).val then .s0 else .s1


def coalA : CoalitionCode Ag := fun a => match a with | .a => true | .b => false

example : (coalitionMoves tiny coalA .s0).card = 2 := by decide
example : (coalitionMoves tiny (flipCoal coalA) .s0).card = 2 := by decide
example : (responseStates tiny coalA .s0
    (fun _ => ⟨0, by simp [moves]⟩)).card = 2 := by decide

end Regression

#print axioms decode_encode_local
#print axioms encode_decode_local
#print axioms decode_encode_coalition
#print axioms encode_decode_coalition
#print axioms coalitionMoves_semantic_exact
#print axioms combineCodes_eq_combineMoves
#print axioms mem_responseStates_iff
#print axioms mem_coalitionResponseStates_iff

end ACGFiniteMoves
