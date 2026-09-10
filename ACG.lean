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

/-- Ámbito finito del autómata; el estado inicial ya garantiza Q no vacío. -/
def ACG.InThesisScope {Alphabet Agt Q : Type} (_A : ACG Alphabet Agt Q) : Prop :=
  Finite Alphabet ∧ Finite Agt ∧ Nonempty Agt ∧ Finite Q

/-- Cobertura de UN átomo por las etiquetas de hijos.
Cada átomo cuantifica sus propios movimientos, sin exigir un testigo común. -/
def acgAtomCoverage {P Agt S Q : Type} (C : CGS P Agt S)
    (L : Q × S → Prop) (s : S) : StrategicAtom Q Agt → Prop
  | .silent q => L (q, s)
  | .box q A => ∃ mu : CoalitionMove C A s,
      ∀ nu : CoalitionMove C (complement A) s,
        L (q, C.tau s (combineMoves C A s mu nu))
  | .diamond q A => ∀ nu : CoalitionMove C (complement A) s,
      ∃ mu : CoalitionMove C A s,
        L (q, C.tau s (combineMoves C A s mu nu))

theorem complementOutcome_iff_combine {P Agt S : Type}
    (C : CGS P Agt S) (A : Agt → Prop) (s : S)
    (nu : CoalitionMove C (complement A) s) (t : S) :
    moveOutcome C (complement A) s nu t ↔
      ∃ mu : CoalitionMove C A s, C.tau s (combineMoves C A s mu nu) = t := by
  constructor
  · rintro ⟨d, hd, ht⟩
    refine ⟨restrictJoint C s d A, ?_⟩
    rw [← hd]
    exact (congrArg (C.tau s) (combine_restrictions C A s d)).trans ht
  · rintro ⟨mu, ht⟩
    exact ⟨combineMoves C A s mu nu, restrict_combine_right C A s mu nu, ht⟩

theorem acg_box_coverage_iff {P Agt S Q : Type} (C : CGS P Agt S)
    (L : Q × S → Prop) (s : S) (q : Q) (A : Agt → Prop) :
    acgAtomCoverage C L s (.box q A) ↔
      ∃ mu : CoalitionMove C A s,
        ∀ t, moveOutcome C A s mu t → L (q, t) := by
  constructor
  · rintro ⟨mu, hmu⟩
    refine ⟨mu, ?_⟩
    intro t ht
    obtain ⟨nu, heq⟩ := (moveOutcome_iff_complement C A s mu t).mp ht
    rw [← heq]
    exact hmu nu
  · rintro ⟨mu, hmu⟩
    refine ⟨mu, ?_⟩
    intro nu
    apply hmu
    exact ⟨combineMoves C A s mu nu, restrict_combine_left C A s mu nu, rfl⟩

/-- Diamond equivale a un contramovimiento contra la coalición complementaria.
La respuesta puede depender del movimiento recibido. -/
theorem acg_diamond_coverage_iff_counterMove {P Agt S Q : Type}
    (C : CGS P Agt S) (L : Q × S → Prop) (s : S) (q : Q) (A : Agt → Prop) :
    acgAtomCoverage C L s (.diamond q A) ↔
      ∃ muc : CounterMove C (complement A) s,
        ∀ t, counterMoveOutcome C (complement A) s muc t → L (q, t) := by
  constructor
  · intro h
    have ht (nu : CoalitionMove C (complement A) s) :
        ∃ t, moveOutcome C (complement A) s nu t ∧ L (q, t) := by
      obtain ⟨mu, hmu⟩ := h nu
      exact ⟨C.tau s (combineMoves C A s mu nu),
        ⟨combineMoves C A s mu nu, restrict_combine_right C A s mu nu, rfl⟩, hmu⟩
    let f : CoalitionMove C (complement A) s → S :=
      fun nu => Classical.choose (ht nu)
    let muc : CounterMove C (complement A) s :=
      ⟨f, fun nu => (Classical.choose_spec (ht nu)).1⟩
    refine ⟨muc, ?_⟩
    rintro t ⟨nu, heq⟩
    change f nu = t at heq
    rw [← heq]
    exact (Classical.choose_spec (ht nu)).2
  · rintro ⟨muc, hgood⟩
    intro nu
    obtain ⟨mu, heq⟩ := (complementOutcome_iff_combine C A s nu (muc.val nu)).mp
      (muc.property nu)
    refine ⟨mu, ?_⟩
    rw [heq]
    exact hgood (muc.val nu) ⟨nu, rfl⟩

/-- La negación de forall-exists se refiere al orden exacto de los movimientos. -/
theorem acg_diamond_quantifier_duality {P Agt S Q : Type}
    (C : CGS P Agt S) (L : Q × S → Prop) (s : S) (q : Q) (A : Agt → Prop) :
    acgAtomCoverage C L s (.diamond q A) ↔
      ¬ (∃ nu : CoalitionMove C (complement A) s,
        ∀ mu : CoalitionMove C A s,
          ¬ L (q, C.tau s (combineMoves C A s mu nu))) := by
  simp only [acgAtomCoverage, not_exists, not_forall, not_not]

abbrev ACGRun (Q S : Type) := RunTree (Q × S)

def validACGRunFrom {P Agt S Q : Type} (C : CGS P Agt S)
    (A : ACG (P → Prop) Agt Q) (q : Q) (s : S) (r : ACGRun Q S) : Prop :=
  r.label [] = (q, s) ∧
  ∀ node, r.nodes node →
    ∃ H : StrategicAtom Q Agt → Prop,
      evalPosBool H (A.delta (r.label node).1 (C.labeling (r.label node).2)) ∧
      ∀ atom, H atom → acgAtomCoverage C (runChildLabels r node) (r.label node).2 atom

/-- Todos los estados de una rama cuentan, incluidos los de pasos silenciosos. -/
def acceptingACGRun {P Agt S Q : Type} (A : ACG (P → Prop) Agt Q)
    (r : ACGRun Q S) : Prop :=
  ∀ branch, RunBranch r branch →
    buchiCondition A.B (fun n => (r.label (branch n)).1)

def AcceptsCGSByRunFrom {P Agt S Q : Type} (C : CGS P Agt S)
    (A : ACG (P → Prop) Agt Q) (q : Q) (s : S) : Prop :=
  ∃ r : ACGRun Q S, validACGRunFrom C A q s r ∧ acceptingACGRun A r

def AcceptsCGSByRun {P Agt S Q : Type} (C : CGS P Agt S)
    (A : ACG (P → Prop) Agt Q) : Prop :=
  AcceptsCGSByRunFrom C A A.q0 C.s0

theorem acg_accepts_top_by_run {P Agt S Q : Type} (C : CGS P Agt S)
    (A : ACG (P → Prop) Agt Q) (q : Q) (s : S)
    (htop : A.delta q (C.labeling s) = .top) : AcceptsCGSByRunFrom C A q s := by
  refine ⟨singletonRun (q, s), ⟨rfl, ?_⟩, ?_⟩
  · intro node hn
    change node = [] at hn
    subst node
    refine ⟨(fun _ => False), ?_, ?_⟩
    · change evalPosBool _ (A.delta q (C.labeling s))
      rw [htop]
      exact True.intro
    · intro atom h
      exact False.elim h
  · intro branch hb
    exact False.elim (singletonRun_no_branch (q, s) branch hb)

theorem acg_rejects_bot_by_run {P Agt S Q : Type} (C : CGS P Agt S)
    (A : ACG (P → Prop) Agt Q) (q : Q) (s : S)
    (hbot : A.delta q (C.labeling s) = .bot) : ¬ AcceptsCGSByRunFrom C A q s := by
  rintro ⟨r, hv, _⟩
  obtain ⟨H, hH, _⟩ := hv.2 [] r.root
  rw [hv.1] at hH
  change evalPosBool H (A.delta q (C.labeling s)) at hH
  rw [hbot] at hH
  exact hH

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

/-- Juego total con opciones de rendición: cada arista adicional va al sumidero
perdedor del jugador que la elige. Su relación con el juego sin rendiciones
y con las ejecuciones se debe justificar, no asumir por definición. -/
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

/-- Nombre histórico del repositorio: aceptación POSICIONAL en el juego.
No es todavía un teorema de equivalencia con AcceptsCGSByRun. -/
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

-- Semánticas separadas hasta demostrar sus correspondencias.
def AcceptsCGSByHistoryFrom {P Agt S Q : Type} (C : CGS P Agt S)
    (A : ACG (P → Prop) Agt Q) (q : Q) (s : S) : Prop :=
  ∃ sigma : HistoryStrategy (ACGGamePos C Q),
    HistoryWinningStrategyAcc (acgAcceptanceGame C A) sigma (.statePos q s)

theorem acg_positional_implies_history {P Agt S Q : Type}
    (C : CGS P Agt S) (A : ACG (P → Prop) Agt Q) (h : AcceptsCGS C A) :
    AcceptsCGSByHistoryFrom C A A.q0 C.s0 := by
  obtain ⟨sigma, hs⟩ := h
  exact ⟨historyOfMemoryless sigma,
    positional_win_is_history_win_acc (acgAcceptanceGame C A) sigma _ hs⟩

theorem acg_box_response_iff {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (q : Q) (s t : S) (A : Agt → Prop)
    (mu : CoalitionMove C A s) :
    acgE C M (.boxChoice s q A mu) (.statePos q t) ↔ moveOutcome C A s mu t := by
  change (q = q ∧ ∃ nu : CoalitionMove C (complement A) s,
    t = C.tau s (combineMoves C A s mu nu)) ↔ _
  rw [moveOutcome_iff_complement C A s mu t]
  constructor
  · rintro ⟨_, nu, heq⟩
    exact ⟨nu, heq.symm⟩
  · rintro ⟨nu, heq⟩
    exact ⟨rfl, nu, heq.symm⟩

theorem acg_diamond_response_iff {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (q : Q) (s t : S) (A : Agt → Prop)
    (nu : CoalitionMove C (complement A) s) :
    acgE C M (.diaChoice s q A nu) (.statePos q t) ↔
      moveOutcome C (complement A) s nu t := by
  change (q = q ∧ ∃ mu : CoalitionMove C A s,
    t = C.tau s (combineMoves C A s mu nu)) ↔ _
  rw [complementOutcome_iff_combine C A s nu t]
  constructor
  · rintro ⟨_, mu, heq⟩
    exact ⟨mu, heq.symm⟩
  · rintro ⟨mu, heq⟩
    exact ⟨rfl, mu, heq.symm⟩

theorem acg_silent_step_iff {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (q q' : Q) (s t : S) :
    acgE C M (.atomPos s (.silent q)) (.statePos q' t) ↔ q' = q ∧ t = s := Iff.rfl

theorem acgE_top_iff {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (pos : ACGGamePos C Q) :
    acgE C M .topPos pos ↔ pos = .topPos := by
  cases pos <;> simp [acgE]

theorem acgE_bot_iff {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (pos : ACGGamePos C Q) :
    acgE C M .botPos pos ↔ pos = .botPos := by
  cases pos <;> simp [acgE]

#print axioms acg_box_coverage_iff
#print axioms acg_diamond_coverage_iff_counterMove
#print axioms acg_diamond_quantifier_duality
#print axioms acg_accepts_top_by_run
#print axioms acg_rejects_bot_by_run
#print axioms acg_positional_implies_history
#print axioms acg_box_response_iff
#print axioms acg_diamond_response_iff
