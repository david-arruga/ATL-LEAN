import Games

open Classical

-- =====================================================================
-- 1. ÁTOMOS ESTRATÉGICOS Y AUTÓMATAS ACG (Definición 2.6 de la Tesis)
-- =====================================================================

inductive StrategicAtom (Q Agt : Type)
  | silent  (q' : Q)
  | box     (q' : Q) (A : Agt → Prop)
  | diamond (q' : Q) (A : Agt → Prop)

structure ACG (Alphabet Agt Q : Type) where
  q0 : Q
  delta : Q → Alphabet → PosBool (StrategicAtom Q Agt)
  B : Q → Prop

-- =====================================================================
-- 2. ÁRBOL DE EJECUCIÓN DE UN ACG (Run Tree - Definición 2.7)
-- =====================================================================

def validACGNode {P Agt S Q : Type} (C : CGS P Agt S) (A : ACG (P → Prop) Agt Q)
    (q : Q) (s : S) (succs : (Q × S) → Prop) : Prop :=
  ∃ (H : StrategicAtom Q Agt → Prop),
    evalPosBool H (A.delta q (C.labeling s)) ∧
    ∀ atom, H atom →
      match atom with
      | StrategicAtom.silent q' => succs (q', s)
      | StrategicAtom.box q' A_coal =>
          ∃ (muA : CoalitionMove C A_coal s),
            ∀ (muAc : CoalitionMove C (complement A_coal) s),
              succs (q', C.tau s (combineMoves C A_coal s muA muAc))
      | StrategicAtom.diamond q' A_coal =>
          ∀ (muAc : CoalitionMove C (complement A_coal) s),
            ∃ (muA : CoalitionMove C A_coal s),
              succs (q', C.tau s (combineMoves C A_coal s muA muAc))

-- =====================================================================
-- 3. JUEGO DE ACEPTACIÓN ACG (2-Player Acceptance Game - 5 Vértices)
-- =====================================================================

inductive ACGGamePos {P Agt S : Type} (C : CGS P Agt S) (Q : Type)
  | statePos (q : Q) (s : S)
  | modelPos (s : S) (H : StrategicAtom Q Agt → Prop)
  | atomPos  (s : S) (a : StrategicAtom Q Agt)
  | boxChoice (s : S) (q' : Q) (A_coal : Agt → Prop) (muA : CoalitionMove C A_coal s)
  | diaChoice (s : S) (q' : Q) (A_coal : Agt → Prop) (muAc : CoalitionMove C (complement A_coal) s)

def acgE {P Agt S Q : Type} (C : CGS P Agt S) (A : ACG (P → Prop) Agt Q) :
    ACGGamePos C Q → ACGGamePos C Q → Prop
  | ACGGamePos.statePos q s, ACGGamePos.modelPos s' H =>
      s = s' ∧ evalPosBool H (A.delta q (C.labeling s))
  | ACGGamePos.modelPos s H, ACGGamePos.atomPos s' a =>
      s = s' ∧ H a
  | ACGGamePos.atomPos s (StrategicAtom.silent q'), ACGGamePos.statePos q'' s' =>
      q'' = q' ∧ s' = s
  | ACGGamePos.atomPos s (StrategicAtom.box q' A_coal), ACGGamePos.boxChoice s' q'' A_coal' _ =>
      s = s' ∧ q' = q'' ∧ A_coal = A_coal'
  | ACGGamePos.boxChoice s q' A_coal muA, ACGGamePos.statePos q'' s' =>
      q'' = q' ∧ ∃ (muAc : CoalitionMove C (complement A_coal) s),
        s' = C.tau s (combineMoves C A_coal s muA muAc)
  | ACGGamePos.atomPos s (StrategicAtom.diamond q' A_coal), ACGGamePos.diaChoice s' q'' A_coal' _ =>
      s = s' ∧ q' = q'' ∧ A_coal = A_coal'
  | ACGGamePos.diaChoice s q' A_coal muAc, ACGGamePos.statePos q'' s' =>
      q'' = q' ∧ ∃ (muA : CoalitionMove C A_coal s),
        s' = C.tau s (combineMoves C A_coal s muA muAc)
  | _, _ => False

def acgArena {P Agt S Q : Type} (C : CGS P Agt S) (A : ACG (P → Prop) Agt Q) : Arena (ACGGamePos C Q) where
  V_acc := fun pos => match pos with
    | ACGGamePos.statePos _ _ => True
    | ACGGamePos.modelPos _ _ => False
    | ACGGamePos.atomPos _ (StrategicAtom.silent _) => False
    | ACGGamePos.atomPos _ (StrategicAtom.box _ _) => True
    | ACGGamePos.atomPos _ (StrategicAtom.diamond _ _) => False
    | ACGGamePos.boxChoice _ _ _ _ => False
    | ACGGamePos.diaChoice _ _ _ _ => True
  V_rej := fun pos => match pos with
    | ACGGamePos.statePos _ _ => False
    | ACGGamePos.modelPos _ _ => True
    | ACGGamePos.atomPos _ (StrategicAtom.silent _) => True
    | ACGGamePos.atomPos _ (StrategicAtom.box _ _) => False
    | ACGGamePos.atomPos _ (StrategicAtom.diamond _ _) => True
    | ACGGamePos.boxChoice _ _ _ _ => True
    | ACGGamePos.diaChoice _ _ _ _ => False
  partition := fun pos => match pos with
    | ACGGamePos.statePos _ _ => by dsimp; simp
    | ACGGamePos.modelPos _ _ => by dsimp; simp
    | ACGGamePos.atomPos _ (StrategicAtom.silent _) => by dsimp; simp
    | ACGGamePos.atomPos _ (StrategicAtom.box _ _) => by dsimp; simp
    | ACGGamePos.atomPos _ (StrategicAtom.diamond _ _) => by dsimp; simp
    | ACGGamePos.boxChoice _ _ _ _ => by dsimp; simp
    | ACGGamePos.diaChoice _ _ _ _ => by dsimp; simp
  E := acgE C A
  total := fun _ => sorry

def acgBuchiSet {P Agt S Q : Type} {C : CGS P Agt S} (A : ACG (P → Prop) Agt Q) : ACGGamePos C Q → Prop
  | ACGGamePos.statePos q _ => A.B q
  | _ => False

def acgAcceptanceGame {P Agt S Q : Type} (C : CGS P Agt S) (A : ACG (P → Prop) Agt Q) : Game (ACGGamePos C Q) :=
  buchiGame (acgArena C A) (acgBuchiSet A)

def AcceptsCGS {P Agt S Q : Type} (C : CGS P Agt S) (A : ACG (P → Prop) Agt Q) : Prop :=
  WinningRegionAcc (acgAcceptanceGame C A) (ACGGamePos.statePos A.q0 C.s0)

-- =====================================================================
-- 4. LEMAS DE INVERSIÓN ESTRUCTURAL
-- =====================================================================

theorem acgE_state_inv {P Agt S Q : Type} {C : CGS P Agt S} {A : ACG (P → Prop) Agt Q}
    {q : Q} {s : S} {pos : ACGGamePos C Q}
    (h : acgE C A (ACGGamePos.statePos q s) pos) :
    ∃ (H : StrategicAtom Q Agt → Prop), pos = ACGGamePos.modelPos s H ∧ evalPosBool H (A.delta q (C.labeling s)) := by
  cases pos with
  | modelPos s' H =>
      rcases h with ⟨rfl, h_eval⟩
      exact ⟨H, rfl, h_eval⟩
  | statePos _ _ => exact False.elim h
  | atomPos _ _ => exact False.elim h
  | boxChoice _ _ _ _ => exact False.elim h
  | diaChoice _ _ _ _ => exact False.elim h

theorem acgE_box_inv {P Agt S Q : Type} {C : CGS P Agt S} {A : ACG (P → Prop) Agt Q}
    {s : S} {q' : Q} {A_coal : Agt → Prop} {pos : ACGGamePos C Q}
    (h : acgE C A (ACGGamePos.atomPos s (StrategicAtom.box q' A_coal)) pos) :
    ∃ (muA : CoalitionMove C A_coal s), pos = ACGGamePos.boxChoice s q' A_coal muA := by
  cases pos with
  | boxChoice s' q'' A_coal' muA =>
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨muA, rfl⟩
  | statePos _ _ => exact False.elim h
  | modelPos _ _ => exact False.elim h
  | atomPos _ _ => exact False.elim h
  | diaChoice _ _ _ _ => exact False.elim h
