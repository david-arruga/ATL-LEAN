import ATLCompilation

/-! Executable local transition emission for the occurrence-based compiler.
Only interpretation into the Prop-valued mathematical specification is
noncomputable. This module does not yet allocate a whole automaton or prove
a runtime bound. Coalition codes and references are parameters. -/
namespace ATLExecutable
open ATLCompilation

inductive Schema (P C R : Type)
  | truth : Bool → Schema P C R
  | test : Bool → P → Schema P C R
  | silent : R → Schema P C R
  | box : R → C → Schema P C R
  | diamond : R → C → Schema P C R
  | conj : Schema P C R → Schema P C R → Schema P C R
  | disj : Schema P C R → Schema P C R → Schema P C R

/-- One parsed constructor; children and self are stored by reference. -/
inductive Node (P C R : Type)
  | truth : Bool → Node P C R
  | lit : Bool → P → Node P C R
  | conj : R → R → Node P C R
  | disj : R → R → Node P C R
  | next : Bool → C → R → Node P C R
  | globally : Bool → C → R → Node P C R
  | until : Bool → C → R → R → Node P C R

def emit {P C R : Type} (flip : C → C) (neg : R → R) (self : R) :
    Node P C R → Schema P C R
  | .truth b => .truth b
  | .lit b p => .test b p
  | .conj f g => .conj (.silent f) (.silent g)
  | .disj f g => .disj (.silent f) (.silent g)
  | .next false A f => .box f A
  | .next true A f => .diamond (neg f) (flip A)
  | .globally false A f => .conj (.silent f) (.box self A)
  | .globally true A f => .disj (.silent (neg f)) (.diamond self (flip A))
  | .until false A f g => .disj (.silent g) (.conj (.silent f) (.box self A))
  | .until true A f g =>
      .conj (.silent (neg g)) (.disj (.silent (neg f)) (.diamond self (flip A)))

def acceptingBit {P C R : Type} : Node P C R → Bool
  | .globally false _ _ | .until true _ _ _ => true
  | _ => false

def schemaSize {P C R : Type} : Schema P C R → Nat
  | .conj f g | .disj f g => 1 + schemaSize f + schemaSize g
  | _ => 1

/-- Count records in the emitted expression, not machine execution steps. -/
theorem emit_size_le {P C R : Type} (flip : C → C) (neg : R → R)
    (self : R) (n : Node P C R) :
    schemaSize (emit flip neg self n) ≤ 5 := by
  cases n with
  | truth b => simp [emit, schemaSize]
  | lit b p => simp [emit, schemaSize]
  | conj f g => simp [emit, schemaSize]
  | disj f g => simp [emit, schemaSize]
  | next b A f => cases b <;> simp [emit, schemaSize]
  | globally b A f => cases b <;> simp [emit, schemaSize]
  | «until» b A f g => cases b <;> simp [emit, schemaSize]

def meaning {P C R Agt : Type} (coal : C → Agt → Prop)
    (label : R → Form P Agt) : Node P C R → Form P Agt
  | .truth b => .truth b
  | .lit b p => .lit b p
  | .conj f g => .conj (label f) (label g)
  | .disj f g => .disj (label f) (label g)
  | .next b A f => .next b (coal A) (label f)
  | .globally b A f => .globally b (coal A) (label f)
  | .until b A f g => .until b (coal A) (label f) (label g)

open Classical in
noncomputable def interpret {P C R Agt : Type} (coal : C → Agt → Prop)
    (label : R → Form P Agt) (sigma : P → Prop) :
    Schema P C R → PosBool (StrategicAtom (Form P Agt) Agt)
  | .truth b => if b then .top else .bot
  | .test b p => if signedTruth b (sigma p) then .top else .bot
  | .silent r => .var (.silent (label r))
  | .box r A => .var (.box (label r) (coal A))
  | .diamond r A => .var (.diamond (label r) (coal A))
  | .conj f g => .and (interpret coal label sigma f) (interpret coal label sigma g)
  | .disj f g => .or (interpret coal label sigma f) (interpret coal label sigma g)

/-- Local correctness under the contracts the global allocator must establish. -/
theorem emit_correct {P C R Agt : Type}
    (coal : C → Agt → Prop) (flip : C → C) (neg : R → R)
    (label : R → Form P Agt)
    (hflip : ∀ A, coal (flip A) = complement (coal A))
    (hneg : ∀ r, label (neg r) = negate (label r))
    (self : R) (n : Node P C R) (hself : label self = meaning coal label n)
    (sigma : P → Prop) :
    interpret coal label sigma (emit flip neg self n) =
      deltaSpec (meaning coal label n) sigma := by
  cases n with
  | truth b => cases b <;> simp [emit, interpret, meaning, deltaSpec]
  | lit b p => rfl
  | conj f g => rfl
  | disj f g => rfl
  | next b A f => cases b <;> simp [emit, interpret, meaning, deltaSpec, hflip, hneg]
  | globally b A f =>
      cases b <;> simp_all [emit, interpret, meaning, deltaSpec]
  | «until» b A f g =>
      cases b <;> simp_all [emit, interpret, meaning, deltaSpec]

theorem acceptingBit_correct {P C R Agt : Type}
    (coal : C → Agt → Prop) (label : R → Form P Agt) (n : Node P C R) :
    acceptingBit n = true ↔ buchiSpec (meaning coal label n) := by
  cases n with
  | truth b => cases b <;> simp [acceptingBit, meaning, buchiSpec]
  | lit b p => simp [acceptingBit, meaning, buchiSpec]
  | conj f g => simp [acceptingBit, meaning, buchiSpec]
  | disj f g => simp [acceptingBit, meaning, buchiSpec]
  | next b A f => cases b <;> simp [acceptingBit, meaning, buchiSpec]
  | globally b A f => cases b <;> simp [acceptingBit, meaning, buchiSpec]
  | «until» b A f g => cases b <;> simp [acceptingBit, meaning, buchiSpec]

-- A concrete executable instance: signed references and Boolean coalition codes.
-- These reductions cover the two negative continuation polarities.
example :
    emit Bool.not (fun r : Nat => r + 1) 8
      (Node.globally true true 2 : Node Nat Bool Nat) =
    Schema.disj (.silent 3) (.diamond 8 false) := rfl

example :
    emit Bool.not (fun r : Nat => r + 1) 8
      (Node.until true true 2 4 : Node Nat Bool Nat) =
    Schema.conj (.silent 5) (.disj (.silent 3) (.diamond 8 false)) := rfl

#print axioms emit_size_le
#print axioms emit_correct
#print axioms acceptingBit_correct

end ATLExecutable
