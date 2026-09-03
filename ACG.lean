import Games

open Classical

-- =====================================================================
-- 1. ÁTOMOS ESTRATÉGICOS Y AUTÓMATAS ACG (Definición 2.6 de la Tesis)
-- =====================================================================

/--
  Átomos estratégicos de la Definición 2.6:
  - (q', ε) : átomo silencioso
  - (q', □, A) : átomo universal
  - (q', ♢, A) : átomo existencial
-/
inductive StrategicAtom (Q Agt : Type)
  | silent  (q' : Q)
  | box     (q' : Q) (A : Agt → Prop)
  | diamond (q' : Q) (A : Agt → Prop)

/--
  Autómata sobre Estructuras de Juegos Concurrentes (ACG):
  A = (Σ, Q, q0, δ, B)
-/
structure ACG (Alphabet Agt Q : Type) where
  q0 : Q
  delta : Q → Alphabet → PosBool (StrategicAtom Q Agt)
  B : Q → Prop

-- =====================================================================
-- 2. ÁRBOL DE EJECUCIÓN DE UN ACG (Run Tree - Definición 2.7)
-- =====================================================================

/--
  Validación semántica local de un nodo del Run Tree:
  Garantiza la existencia del conjunto H de átomos que satisface δ(q, l(s))
  y verifica las condiciones para átomos universales, existenciales y silenciosos.
-/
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
-- 3. JUEGO DE ACEPTACIÓN ACG (2-Player Acceptance Game)
-- =====================================================================

/-- Vértices del juego de aceptación entre Accept y Reject -/
inductive ACGGamePos (Q S Agt : Type)
  | statePos (q : Q) (s : S)
  | atomPos  (s : S) (a : StrategicAtom Q Agt)

/-- Relación de transición E en la arena del juego de aceptación -/
def acgE {P Agt S Q : Type} (C : CGS P Agt S) (A : ACG (P → Prop) Agt Q) :
    ACGGamePos Q S Agt → ACGGamePos Q S Agt → Prop
  | ACGGamePos.statePos q s, ACGGamePos.atomPos s' a =>
      s = s' ∧ ∃ (H : StrategicAtom Q Agt → Prop),
        evalPosBool H (A.delta q (C.labeling s)) ∧ H a
  | ACGGamePos.atomPos s (StrategicAtom.silent q'), ACGGamePos.statePos q'' s' =>
      q'' = q' ∧ s' = s
  | ACGGamePos.atomPos s (StrategicAtom.box q' _), ACGGamePos.statePos q'' s' =>
      q'' = q' ∧ IsSuccessor C s s'
  | ACGGamePos.atomPos s (StrategicAtom.diamond q' _), ACGGamePos.statePos q'' s' =>
      q'' = q' ∧ IsSuccessor C s s'
  | _, _ => False

/-- Construcción de la Arena del Juego de Aceptación para un ACG sobre una CGS -/
def acgArena {P Agt S Q : Type} (C : CGS P Agt S) (A : ACG (P → Prop) Agt Q) : Arena (ACGGamePos Q S Agt) where
  V_acc := fun pos => match pos with
    | ACGGamePos.statePos _ _ => True
    | ACGGamePos.atomPos _ _  => False
  V_rej := fun pos => match pos with
    | ACGGamePos.statePos _ _ => False
    | ACGGamePos.atomPos _ _  => True
  partition := fun pos => match pos with
    | ACGGamePos.statePos _ _ => by simp
    | ACGGamePos.atomPos _ _  => by simp
  E := acgE C A
  total := fun _ => sorry

/-- Conjunto de recurrencia de Büchi sobre los estados del autómata -/
def acgBuchiSet {P Agt S Q : Type} (A : ACG (P → Prop) Agt Q) : ACGGamePos Q S Agt → Prop
  | ACGGamePos.statePos q _ => A.B q
  | ACGGamePos.atomPos _ _  => False

/-- El juego de aceptación completo como una instancia de Büchi Game -/
def acgAcceptanceGame {P Agt S Q : Type} (C : CGS P Agt S) (A : ACG (P → Prop) Agt Q) : Game (ACGGamePos Q S Agt) :=
  buchiGame (acgArena C A) (acgBuchiSet A)

-- =====================================================================
-- 4. TEOREMA DE ACEPTACIÓN DE CGS MEDIANTE ESTRATEGIA GANADORA
-- =====================================================================

/--
  Una CGS C es aceptada por un ACG A si el jugador Accept tiene una estrategia
  ganadora en el juego de Büchi partiendo de la posición inicial (q0, s0).
-/
def AcceptsCGS {P Agt S Q : Type} (C : CGS P Agt S) (A : ACG (P → Prop) Agt Q) : Prop :=
  WinningRegionAcc (acgAcceptanceGame C A) (ACGGamePos.statePos A.q0 C.s0)

#check StrategicAtom
#check ACG
#check validACGNode
#check acgAcceptanceGame
#check AcceptsCGS
