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
-- 2. JUEGO DE ACEPTACIÓN ACG (2-Player Acceptance Game)
-- =====================================================================

/-- Vértices del juego de aceptación, incluyendo los sumideros (⊤) y (⊥) de la tesis -/
inductive ACGGamePos {P Agt S : Type} (C : CGS P Agt S) (Q : Type)
  | statePos (q : Q) (s : S)
  | modelPos (s : S) (H : StrategicAtom Q Agt → Prop)
  | atomPos  (s : S) (a : StrategicAtom Q Agt)
  | boxChoice (s : S) (q' : Q) (A_coal : Agt → Prop) (muA : CoalitionMove C A_coal s)
  | diaChoice (s : S) (q' : Q) (A_coal : Agt → Prop) (muAc : CoalitionMove C (complement A_coal) s)
  | topPos
  | botPos

/-- Relación de transición E del juego de aceptación con caídas a sumideros -/
def acgE {P Agt S Q : Type} (C : CGS P Agt S) (A : ACG (P → Prop) Agt Q) :
    ACGGamePos C Q → ACGGamePos C Q → Prop
  | ACGGamePos.statePos q s, ACGGamePos.modelPos s' H =>
      s = s' ∧ evalPosBool H (A.delta q (C.labeling s))
  | ACGGamePos.statePos _ _, ACGGamePos.botPos => True
  | ACGGamePos.modelPos s H, ACGGamePos.atomPos s' a =>
      s = s' ∧ H a
  | ACGGamePos.modelPos _ _, ACGGamePos.topPos => True
  | ACGGamePos.atomPos s (StrategicAtom.silent q'), ACGGamePos.statePos q'' s' =>
      q'' = q' ∧ s' = s
  | ACGGamePos.atomPos s (StrategicAtom.box q' A_coal), ACGGamePos.boxChoice s' q'' A_coal' _ =>
      s = s' ∧ q' = q'' ∧ A_coal = A_coal'
  | ACGGamePos.atomPos _ (StrategicAtom.box _ _), ACGGamePos.botPos => True
  | ACGGamePos.boxChoice s q' A_coal muA, ACGGamePos.statePos q'' s' =>
      q'' = q' ∧ ∃ (muAc : CoalitionMove C (complement A_coal) s),
        s' = C.tau s (combineMoves C A_coal s muA muAc)
  | ACGGamePos.boxChoice _ _ _ _, ACGGamePos.topPos => True
  | ACGGamePos.atomPos s (StrategicAtom.diamond q' A_coal), ACGGamePos.diaChoice s' q'' A_coal' _ =>
      s = s' ∧ q' = q'' ∧ A_coal = A_coal'
  | ACGGamePos.atomPos _ (StrategicAtom.diamond _ _), ACGGamePos.topPos => True
  | ACGGamePos.diaChoice s q' A_coal muAc, ACGGamePos.statePos q'' s' =>
      q'' = q' ∧ ∃ (muA : CoalitionMove C A_coal s),
        s' = C.tau s (combineMoves C A_coal s muA muAc)
  | ACGGamePos.diaChoice _ _ _ _, ACGGamePos.botPos => True
  | ACGGamePos.topPos, ACGGamePos.topPos => True
  | ACGGamePos.botPos, ACGGamePos.botPos => True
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
    | ACGGamePos.topPos => True
    | ACGGamePos.botPos => False
  V_rej := fun pos => match pos with
    | ACGGamePos.statePos _ _ => False
    | ACGGamePos.modelPos _ _ => True
    | ACGGamePos.atomPos _ (StrategicAtom.silent _) => True
    | ACGGamePos.atomPos _ (StrategicAtom.box _ _) => False
    | ACGGamePos.atomPos _ (StrategicAtom.diamond _ _) => True
    | ACGGamePos.boxChoice _ _ _ _ => True
    | ACGGamePos.diaChoice _ _ _ _ => False
    | ACGGamePos.topPos => False
    | ACGGamePos.botPos => True
  partition := fun pos => match pos with
    | ACGGamePos.statePos _ _ => by dsimp; simp
    | ACGGamePos.modelPos _ _ => by dsimp; simp
    | ACGGamePos.atomPos _ (StrategicAtom.silent _) => by dsimp; simp
    | ACGGamePos.atomPos _ (StrategicAtom.box _ _) => by dsimp; simp
    | ACGGamePos.atomPos _ (StrategicAtom.diamond _ _) => by dsimp; simp
    | ACGGamePos.boxChoice _ _ _ _ => by dsimp; simp
    | ACGGamePos.diaChoice _ _ _ _ => by dsimp; simp
    | ACGGamePos.topPos => by dsimp; simp
    | ACGGamePos.botPos => by dsimp; simp
  E := acgE C A
  total := fun pos => match pos with
    | ACGGamePos.statePos _ _ => ⟨ACGGamePos.botPos, trivial⟩
    | ACGGamePos.modelPos _ _ => ⟨ACGGamePos.topPos, trivial⟩
    | ACGGamePos.atomPos _ (StrategicAtom.silent q') => ⟨ACGGamePos.statePos q' _, ⟨rfl, rfl⟩⟩
    | ACGGamePos.atomPos _ (StrategicAtom.box _ _) => ⟨ACGGamePos.botPos, trivial⟩
    | ACGGamePos.atomPos _ (StrategicAtom.diamond _ _) => ⟨ACGGamePos.topPos, trivial⟩
    | ACGGamePos.boxChoice _ _ _ _ => ⟨ACGGamePos.topPos, trivial⟩
    | ACGGamePos.diaChoice _ _ _ _ => ⟨ACGGamePos.botPos, trivial⟩
    | ACGGamePos.topPos => ⟨ACGGamePos.topPos, trivial⟩
    | ACGGamePos.botPos => ⟨ACGGamePos.botPos, trivial⟩

/-- Conjunto de aceptación Büchi: incluye los estados F y el nodo (⊤) -/
def acgBuchiSet {P Agt S Q : Type} {C : CGS P Agt S} (A : ACG (P → Prop) Agt Q) : ACGGamePos C Q → Prop
  | ACGGamePos.statePos q _ => A.B q
  | ACGGamePos.topPos => True
  | _ => False

def acgAcceptanceGame {P Agt S Q : Type} (C : CGS P Agt S) (A : ACG (P → Prop) Agt Q) : Game (ACGGamePos C Q) :=
  buchiGame (acgArena C A) (acgBuchiSet A)

def AcceptsCGS {P Agt S Q : Type} (C : CGS P Agt S) (A : ACG (P → Prop) Agt Q) : Prop :=
  WinningRegionAcc (acgAcceptanceGame C A) (ACGGamePos.statePos A.q0 C.s0)

-- =====================================================================
-- 3. LEMAS DE INVERSIÓN ESTRUCTURAL
-- =====================================================================

theorem acgE_state_inv {P Agt S Q : Type} {C : CGS P Agt S} {A : ACG (P → Prop) Agt Q}
    {q : Q} {s : S} {pos : ACGGamePos C Q}
    (h : acgE C A (ACGGamePos.statePos q s) pos) :
    (∃ (H : StrategicAtom Q Agt → Prop), pos = ACGGamePos.modelPos s H ∧ evalPosBool H (A.delta q (C.labeling s))) ∨ pos = ACGGamePos.botPos := by
  cases pos with
  | modelPos s' H =>
      rcases h with ⟨rfl, h_eval⟩
      exact Or.inl ⟨H, rfl, h_eval⟩
  | botPos => exact Or.inr rfl
  | statePos _ _ => exact False.elim h
  | atomPos _ _ => exact False.elim h
  | boxChoice _ _ _ _ => exact False.elim h
  | diaChoice _ _ _ _ => exact False.elim h
  | topPos => exact False.elim h

theorem acgE_box_inv {P Agt S Q : Type} {C : CGS P Agt S} {A : ACG (P → Prop) Agt Q}
    {s : S} {q' : Q} {A_coal : Agt → Prop} {pos : ACGGamePos C Q}
    (h : acgE C A (ACGGamePos.atomPos s (StrategicAtom.box q' A_coal)) pos) :
    (∃ (muA : CoalitionMove C A_coal s), pos = ACGGamePos.boxChoice s q' A_coal muA) ∨ pos = ACGGamePos.botPos := by
  cases pos with
  | boxChoice s' q'' A_coal' muA =>
      rcases h with ⟨rfl, rfl, rfl⟩
      exact Or.inl ⟨muA, rfl⟩
  | botPos => exact Or.inr rfl
  | statePos _ _ => exact False.elim h
  | modelPos _ _ => exact False.elim h
  | atomPos _ _ => exact False.elim h
  | diaChoice _ _ _ _ => exact False.elim h
  | topPos => exact False.elim h
