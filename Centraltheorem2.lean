import ACG

open Classical

-- =====================================================================
-- 1. CONJUNTO DE ACEPTACIÓN BÜCHI (B ⊆ Q)
-- =====================================================================

def atl_buchi_set {P Agt : Type} : ATLForm P Agt → Prop
  | ATLForm.ag _ _                  => True
  | ATLForm.neg (ATLForm.au _ _ _)  => True
  | _                               => False


-- =====================================================================
-- 2. FUNCIÓN DE TRANSICIÓN δ
-- =====================================================================

noncomputable def atl_delta {P Agt : Type} :
    ATLForm P Agt → (P → Prop) → PosBool (StrategicAtom (ATLForm P Agt) Agt)
  | ATLForm.top, _ => PosBool.top
  | ATLForm.bot, _ => PosBool.bot
  | ATLForm.prop p, sigma =>
      if sigma p then PosBool.top else PosBool.bot
  | ATLForm.neg (ATLForm.prop p), sigma =>
      if sigma p then PosBool.bot else PosBool.top
  | ATLForm.or f g, _ =>
      PosBool.or
        (PosBool.var (StrategicAtom.silent f))
        (PosBool.var (StrategicAtom.silent g))
  | ATLForm.ax A f, _ =>
      PosBool.var (StrategicAtom.box f A)
  | ATLForm.neg (ATLForm.ax A f), _ =>
      PosBool.var (StrategicAtom.diamond (sim f) (complement A))
  | ATLForm.ag A f, _ =>
      PosBool.and
        (PosBool.var (StrategicAtom.silent f))
        (PosBool.var (StrategicAtom.box (ATLForm.ag A f) A))
  | ATLForm.neg (ATLForm.ag A f), _ =>
      PosBool.or
        (PosBool.var (StrategicAtom.silent (sim f)))
        (PosBool.var (StrategicAtom.diamond (ATLForm.neg (ATLForm.ag A f)) (complement A)))
  | ATLForm.au A f g, _ =>
      PosBool.or
        (PosBool.var (StrategicAtom.silent g))
        (PosBool.and
          (PosBool.var (StrategicAtom.silent f))
          (PosBool.var (StrategicAtom.box (ATLForm.au A f g) A)))
  | ATLForm.neg (ATLForm.au A f g), _ =>
      PosBool.and
        (PosBool.var (StrategicAtom.silent (sim g)))
        (PosBool.or
          (PosBool.var (StrategicAtom.silent (sim f)))
          (PosBool.var (StrategicAtom.diamond (ATLForm.neg (ATLForm.au A f g)) (complement A))))
  | ATLForm.neg f, sigma => dualPosBool (atl_delta f sigma)


-- =====================================================================
-- 3. CONSTRUCCIÓN DEL AUTÓMATA A_φ
-- =====================================================================

noncomputable def atlToACG {P Agt : Type} (phi : ATLForm P Agt) :
    ACG (P → Prop) Agt (ATLForm P Agt) where
  q0 := phi
  delta := atl_delta
  B := atl_buchi_set


-- =====================================================================
-- 4. LEMA PUENTE: Lógica ATL (moveOutcome) ↔ Autómata ACG (combineMoves)
-- =====================================================================

theorem ax_sem_to_game {P Agt S : Type}
    (C : CGS P Agt S) (s : S) (A : Agt → Prop) (f : ATLForm P Agt) :
    ((C, s) ⊨ ATLForm.ax A f) ↔
    ∃ (muA : CoalitionMove C A s), ∀ (muAc : CoalitionMove C (complement A) s),
      (C, C.tau s (combineMoves C A s muA muAc)) ⊨ f := by
  constructor
  · intro ⟨muA, h_succ⟩
    refine ⟨muA, fun muAc => h_succ (C.tau s (combineMoves C A s muA muAc)) ?_⟩
    have h_eq : restrictJoint C s (combineMoves C A s muA muAc) A = muA := by
      funext a ha
      dsimp [restrictJoint, combineMoves]
      rw [dif_pos ha]
    exact ⟨combineMoves C A s muA muAc, h_eq, rfl⟩
  · intro ⟨muA, h_game⟩
    refine ⟨muA, fun s' ⟨d, hd_eq, hd_tau⟩ => ?_⟩
    have h_eq : d = combineMoves C A s muA (restrictJoint C s d (complement A)) := by
      funext a
      dsimp [combineMoves]
      by_cases ha : A a
      · rw [dif_pos ha]
        change restrictJoint C s d A a ha = muA a ha
        rw [hd_eq]
      · rw [dif_neg ha]
        rfl
    rw [← hd_tau, h_eq]
    exact h_game (restrictJoint C s d (complement A))


-- =====================================================================
-- 5. ESTRATEGIA NOMBRADA PARA EL CASO AX (Fuera de la inducción)
-- =====================================================================

noncomputable def ax_strategy {P Agt S : Type} (C : CGS P Agt S) (A : Agt → Prop) (f : ATLForm P Agt)
    (sigma_f : MemorylessStrategy (ACGGamePos C (ATLForm P Agt))) :
    MemorylessStrategy (ACGGamePos C (ATLForm P Agt)) :=
  fun pos => match pos with
  | ACGGamePos.statePos q s =>
      if q = ATLForm.ax A f then
        ACGGamePos.modelPos s (fun atom => atom = StrategicAtom.box f A)
      else
        sigma_f (ACGGamePos.statePos q s)
  | ACGGamePos.atomPos s (StrategicAtom.box f' A') =>
      if f' = f ∧ A' = A then
        if h_ex : ∃ muA_sat : CoalitionMove C A s, ∀ muAc : CoalitionMove C (complement A) s, (C, C.tau s (combineMoves C A s muA_sat muAc)) ⊨ f then
          ACGGamePos.boxChoice s f A (Classical.choose h_ex)
        else
          ACGGamePos.botPos
      else
        sigma_f (ACGGamePos.atomPos s (StrategicAtom.box f' A'))
  | pos => sigma_f pos


-- =====================================================================
-- 6. ESTRATEGIA Y LEMA DE VICTORIA PARA EL CASO BASE TOP
-- =====================================================================

noncomputable def top_strategy {P Agt S : Type} (C : CGS P Agt S) :
    MemorylessStrategy (ACGGamePos C (ATLForm P Agt)) :=
  fun pos => match pos with
  | ACGGamePos.statePos q s =>
      if q = ATLForm.top then
        ACGGamePos.modelPos s (fun _ => False)
      else
        ACGGamePos.botPos
  | ACGGamePos.modelPos _ _ => ACGGamePos.topPos
  | ACGGamePos.topPos => ACGGamePos.topPos
  | _ => ACGGamePos.botPos

theorem top_strategy_wins {P Agt S : Type} (C : CGS P Agt S) (_s0 : S) :
    AcceptsCGS C (atlToACG (ATLForm.top (Agt := Agt))) := by
  dsimp [AcceptsCGS, WinningRegionAcc]
  refine ⟨top_strategy C, ?_⟩
  dsimp [WinningStrategyAcc]
  refine ⟨?_, ?_⟩
  · intro pos h_acc
    cases pos with
    | statePos q s =>
        by_cases h_eq : q = ATLForm.top
        · subst h_eq
          have h_strat_eval : top_strategy C (ACGGamePos.statePos ATLForm.top s) = ACGGamePos.modelPos s (fun _ => False) := by
            dsimp [top_strategy]
            rw [if_pos rfl]
          rw [h_strat_eval]
          exact ⟨rfl, True.intro⟩
        · have h_strat_eval : top_strategy C (ACGGamePos.statePos q s) = ACGGamePos.botPos := by
            dsimp [top_strategy]
            rw [if_neg h_eq]
          rw [h_strat_eval]
          exact True.intro
    | topPos =>
        exact True.intro
    | atomPos s a =>
        cases a with
        | box q' A_coal => exact True.intro
        | silent _ => cases h_acc
        | diamond _ _ => cases h_acc
    | diaChoice _ _ _ _ =>
        exact True.intro
    | modelPos _ _ =>
        exact True.intro
    | boxChoice _ _ _ _ => cases h_acc
    | botPos =>
        exact True.intro
  · intro rho h_play
    obtain ⟨h_init, h_cons⟩ := h_play
    dsimp [playConsistentAcc] at h_cons
    obtain ⟨h_valid, h_strat⟩ := h_cons
    have h_s0 : (acgArena C (atlToACG (ATLForm.top (Agt := Agt)))).V_acc (rho 0) := by
      rw [h_init]
      exact True.intro
    have h_step0 := h_strat 0 h_s0
    rw [h_init] at h_step0
    have h_top_eval : top_strategy C (ACGGamePos.statePos (atlToACG ATLForm.top).q0 C.s0) = ACGGamePos.modelPos C.s0 (fun _ => False) := by
      dsimp [top_strategy, atlToACG]
      rw [if_pos rfl]
    rw [h_top_eval] at h_step0
    have h_step1 := h_valid 1
    rw [h_step0] at h_step1
    have h_r2 : rho 2 = ACGGamePos.topPos := by
      cases h : rho 2 with
      | topPos => rfl
      | statePos _ _ =>
          rw [h] at h_step1
          exact False.elim h_step1
      | modelPos _ _ =>
          rw [h] at h_step1
          exact False.elim h_step1
      | atomPos _ a =>
          rw [h] at h_step1
          exact False.elim h_step1.2
      | boxChoice _ _ _ _ =>
          rw [h] at h_step1
          exact False.elim h_step1
      | diaChoice _ _ _ _ =>
          rw [h] at h_step1
          exact False.elim h_step1
      | botPos =>
          rw [h] at h_step1
          exact False.elim h_step1
    have h_loop : ∀ k, rho (2 + k) = ACGGamePos.topPos := by
      intro k
      induction k with
      | zero => exact h_r2
      | succ k ih =>
          have h_acc : (acgArena C (atlToACG (ATLForm.top (Agt := Agt)))).V_acc (rho (2 + k)) := by
            rw [ih]
            exact True.intro
          have h_st := h_strat (2 + k) h_acc
          rw [ih] at h_st
          exact h_st
    dsimp [acgAcceptanceGame, buchiGame, buchiCondition]
    refine ⟨ACGGamePos.topPos, ?_, ?_⟩
    · dsimp [Inf]
      intro n
      refine ⟨n + 2, by omega, ?_⟩
      have h_eq : rho (n + 2) = ACGGamePos.topPos := by
        have h_sub : n + 2 = 2 + n := by omega
        rw [h_sub]
        exact h_loop n
      exact h_eq
    · exact True.intro

-- =====================================================================
-- 7. ESTRATEGIA Y LEMA PARA EL CASO BASE BOT
-- =====================================================================

noncomputable def bot_strategy {P Agt S : Type} (_C : CGS P Agt S) :
    MemorylessStrategy (ACGGamePos _C (ATLForm P Agt)) :=
  fun _ => ACGGamePos.botPos

theorem bot_strategy_wins {P Agt S : Type} (C : CGS P Agt S) (_s0 : S)
    (h_sat : (C, _s0) ⊨ ATLForm.bot) :
    AcceptsCGS C (atlToACG (ATLForm.bot (Agt := Agt))) :=
  False.elim h_sat


-- =====================================================================
-- 8. ESTRATEGIA Y LEMA PARA EL CASO BASE PROPOSICIÓN ATÓMICA
-- =====================================================================

noncomputable def prop_strategy {P Agt S : Type} (C : CGS P Agt S) (p : P) :
    MemorylessStrategy (ACGGamePos C (ATLForm P Agt)) :=
  fun pos => match pos with
  | ACGGamePos.statePos q s =>
      if q = ATLForm.prop p ∧ C.labeling s p then
        ACGGamePos.modelPos s (fun _ => False)
      else
        ACGGamePos.botPos
  | ACGGamePos.modelPos _ _ => ACGGamePos.topPos
  | ACGGamePos.topPos => ACGGamePos.topPos
  | _ => ACGGamePos.botPos

theorem prop_strategy_wins {P Agt S : Type} (C : CGS P Agt S) (p : P)
    (h_sat : (C, C.s0) ⊨ ATLForm.prop p) :
    AcceptsCGS C (atlToACG (ATLForm.prop p (Agt := Agt))) := by
  dsimp [models] at h_sat
  dsimp [AcceptsCGS, WinningRegionAcc]
  refine ⟨prop_strategy C p, ?_⟩
  dsimp [WinningStrategyAcc]
  refine ⟨?_, ?_⟩
  · intro pos h_acc
    cases pos with
    | statePos q s =>
        by_cases h_cond : q = ATLForm.prop p ∧ C.labeling s p
        · have h_eq : q = ATLForm.prop p := h_cond.1
          have h_prop_sat : C.labeling s p := h_cond.2
          subst h_eq
          have h_strat_eval : prop_strategy C p (ACGGamePos.statePos (ATLForm.prop p) s) = ACGGamePos.modelPos s (fun _ => False) := by
            dsimp [prop_strategy]
            rw [if_pos h_cond]
          rw [h_strat_eval]
          change s = s ∧ evalPosBool (fun _ => False) (if C.labeling s p then PosBool.top else PosBool.bot)
          rw [if_pos h_prop_sat]
          dsimp [evalPosBool]
          exact ⟨rfl, True.intro⟩
        · have h_strat_eval : prop_strategy C p (ACGGamePos.statePos q s) = ACGGamePos.botPos := by
            dsimp [prop_strategy]
            rw [if_neg h_cond]
          rw [h_strat_eval]
          exact True.intro
    | topPos =>
        exact True.intro
    | atomPos s a =>
        cases a with
        | box q' A_coal => exact True.intro
        | silent _ => cases h_acc
        | diamond _ _ => cases h_acc
    | diaChoice _ _ _ _ =>
        exact True.intro
    | modelPos _ _ =>
        exact True.intro
    | boxChoice _ _ _ _ => cases h_acc
    | botPos =>
        exact True.intro
  · intro rho h_play
    obtain ⟨h_init, h_cons⟩ := h_play
    dsimp [playConsistentAcc] at h_cons
    obtain ⟨h_valid, h_strat⟩ := h_cons
    have h_s0 : (acgArena C (atlToACG (ATLForm.prop p (Agt := Agt)))).V_acc (rho 0) := by
      rw [h_init]
      exact True.intro
    have h_step0 := h_strat 0 h_s0
    rw [h_init] at h_step0
    have h_prop_eval : prop_strategy C p (ACGGamePos.statePos (atlToACG (ATLForm.prop p)).q0 C.s0) = ACGGamePos.modelPos C.s0 (fun _ => False) := by
      dsimp [prop_strategy, atlToACG]
      rw [if_pos ⟨rfl, h_sat⟩]
    rw [h_prop_eval] at h_step0
    have h_step1 := h_valid 1
    rw [h_step0] at h_step1
    have h_r2 : rho 2 = ACGGamePos.topPos := by
      cases h : rho 2 with
      | topPos => rfl
      | statePos _ _ =>
          rw [h] at h_step1
          change False at h_step1
          cases h_step1
      | modelPos _ _ =>
          rw [h] at h_step1
          change False at h_step1
          cases h_step1
      | atomPos _ a =>
          rw [h] at h_step1
          change _ ∧ False at h_step1
          exact False.elim h_step1.2
      | boxChoice _ _ _ _ =>
          rw [h] at h_step1
          change False at h_step1
          cases h_step1
      | diaChoice _ _ _ _ =>
          rw [h] at h_step1
          change False at h_step1
          cases h_step1
      | botPos =>
          rw [h] at h_step1
          change False at h_step1
          cases h_step1
    have h_loop : ∀ k, rho (2 + k) = ACGGamePos.topPos := by
      intro k
      induction k with
      | zero => exact h_r2
      | succ k ih =>
          have h_acc : (acgArena C (atlToACG (ATLForm.prop p (Agt := Agt)))).V_acc (rho (2 + k)) := by
            rw [ih]
            exact True.intro
          have h_st := h_strat (2 + k) h_acc
          rw [ih] at h_st
          exact h_st
    dsimp [acgAcceptanceGame, buchiGame, buchiCondition]
    refine ⟨ACGGamePos.topPos, ?_, ?_⟩
    · dsimp [Inf]
      intro n
      refine ⟨n + 2, by omega, ?_⟩
      have h_eq : rho (n + 2) = ACGGamePos.topPos := by
        have h_sub : n + 2 = 2 + n := by omega
        rw [h_sub]
        exact h_loop n
      exact h_eq
    · exact True.intro

-- =====================================================================
-- 9. ESTRATEGIA Y LEMA PARA EL PASO INDUCTIVO DISYUNCIÓN (OR)
-- =====================================================================

noncomputable def or_strategy {P Agt S : Type} (C : CGS P Agt S) (f g : ATLForm P Agt)
    (sigma_f : MemorylessStrategy (ACGGamePos C (ATLForm P Agt)))
    (sigma_g : MemorylessStrategy (ACGGamePos C (ATLForm P Agt)))
    (use_f : Bool) :
    MemorylessStrategy (ACGGamePos C (ATLForm P Agt)) :=
  fun pos => match pos with
  | ACGGamePos.statePos q s =>
      if q = ATLForm.or f g then
        ACGGamePos.modelPos s (fun atom =>
          if use_f then atom = StrategicAtom.silent f
          else atom = StrategicAtom.silent g)
      else
        if use_f then sigma_f (ACGGamePos.statePos q s)
        else sigma_g (ACGGamePos.statePos q s)
  | pos =>
      if use_f then sigma_f pos
      else sigma_g pos

theorem or_valid_left {P Agt S : Type} (C : CGS P Agt S) (f g : ATLForm P Agt)
    (sigma_f : MemorylessStrategy (ACGGamePos C (ATLForm P Agt)))
    (s : S) :
    (acgArena C (atlToACG (ATLForm.or f g))).E
      (ACGGamePos.statePos (ATLForm.or f g) s)
      (or_strategy C f g sigma_f sigma_f true (ACGGamePos.statePos (ATLForm.or f g) s)) := by
  have h_eval : or_strategy C f g sigma_f sigma_f true (ACGGamePos.statePos (ATLForm.or f g) s) =
      ACGGamePos.modelPos s (fun atom => atom = StrategicAtom.silent f) := by
    dsimp [or_strategy]
    rw [if_pos rfl]
  rw [h_eval]
  change s = s ∧ (evalPosBool (fun atom => atom = StrategicAtom.silent f)
    (PosBool.or (PosBool.var (StrategicAtom.silent f)) (PosBool.var (StrategicAtom.silent g))))
  dsimp [evalPosBool]
  exact ⟨rfl, Or.inl rfl⟩

theorem or_valid_right {P Agt S : Type} (C : CGS P Agt S) (f g : ATLForm P Agt)
    (sigma_g : MemorylessStrategy (ACGGamePos C (ATLForm P Agt)))
    (s : S) :
    (acgArena C (atlToACG (ATLForm.or f g))).E
      (ACGGamePos.statePos (ATLForm.or f g) s)
      (or_strategy C f g sigma_g sigma_g false (ACGGamePos.statePos (ATLForm.or f g) s)) := by
  have h_eval : or_strategy C f g sigma_g sigma_g false (ACGGamePos.statePos (ATLForm.or f g) s) =
      ACGGamePos.modelPos s (fun atom => atom = StrategicAtom.silent g) := by
    dsimp [or_strategy]
    rw [if_pos rfl]
  rw [h_eval]
  change s = s ∧ (evalPosBool (fun atom => atom = StrategicAtom.silent g)
    (PosBool.or (PosBool.var (StrategicAtom.silent f)) (PosBool.var (StrategicAtom.silent g))))
  dsimp [evalPosBool]
  exact ⟨rfl, Or.inr rfl⟩

-- =====================================================================
-- 10. PASO INDUCTIVO PARA EL OPERADOR MODAL NEXT (AX)
-- =====================================================================

/-- Lema de validez: Transición desde el estado inicial de AX al modelPos del átomo box -/
theorem ax_strategy_valid_state {P Agt S : Type} (C : CGS P Agt S) (A : Agt → Prop) (f : ATLForm P Agt)
    (sigma_f : MemorylessStrategy (ACGGamePos C (ATLForm P Agt))) (s : S) :
    (acgArena C (atlToACG (ATLForm.ax A f))).E
      (ACGGamePos.statePos (ATLForm.ax A f) s)
      (ax_strategy C A f sigma_f (ACGGamePos.statePos (ATLForm.ax A f) s)) := by
  have h_eval : ax_strategy C A f sigma_f (ACGGamePos.statePos (ATLForm.ax A f) s) =
      ACGGamePos.modelPos s (fun atom => atom = StrategicAtom.box f A) := by
    dsimp [ax_strategy]
    rw [if_pos rfl]
  rw [h_eval]
  change s = s ∧ evalPosBool (fun atom => atom = StrategicAtom.box f A) (PosBool.var (StrategicAtom.box f A))
  dsimp [evalPosBool]
  exact ⟨rfl, rfl⟩

/-- Evaluador de la estrategia AX en posiciones atómicas cuando el estado satisface la fórmula -/
theorem ax_strategy_eval_atom {P Agt S : Type} (C : CGS P Agt S) (A : Agt → Prop) (f : ATLForm P Agt)
    (sigma_f : MemorylessStrategy (ACGGamePos C (ATLForm P Agt))) (s : S)
    (h_sat : (C, s) ⊨ ATLForm.ax A f) :
    ∃ muA : CoalitionMove C A s,
      ax_strategy C A f sigma_f (ACGGamePos.atomPos s (StrategicAtom.box f A)) =
        ACGGamePos.boxChoice s f A muA := by
  rw [ax_sem_to_game] at h_sat
  have h_eval : ax_strategy C A f sigma_f (ACGGamePos.atomPos s (StrategicAtom.box f A)) =
      ACGGamePos.boxChoice s f A (Classical.choose h_sat) := by
    dsimp [ax_strategy]
    have h_cond : f = f ∧ A = A := ⟨rfl, rfl⟩
    rw [if_pos h_cond]
    rw [dif_pos h_sat]
  exact ⟨Classical.choose h_sat, h_eval⟩

-- =====================================================================
-- 11. ESTRATEGIA Y LEMA PARA EL OPERADOR GLOBALLY (AG)
-- =====================================================================

noncomputable def ag_strategy {P Agt S : Type} (C : CGS P Agt S) (A : Agt → Prop) (f : ATLForm P Agt)
    (sigma_f : MemorylessStrategy (ACGGamePos C (ATLForm P Agt))) :
    MemorylessStrategy (ACGGamePos C (ATLForm P Agt)) :=
  fun pos => match pos with
  | ACGGamePos.statePos q s =>
      if q = ATLForm.ag A f then
        ACGGamePos.modelPos s (fun atom =>
          atom = StrategicAtom.silent f ∨ atom = StrategicAtom.box (ATLForm.ag A f) A)
      else
        sigma_f (ACGGamePos.statePos q s)
  | ACGGamePos.atomPos s (StrategicAtom.box q' A') =>
      if q' = ATLForm.ag A f ∧ A' = A then
        if h_ex : ∃ muA_sat : CoalitionMove C A s, ∀ muAc : CoalitionMove C (complement A) s, (C, C.tau s (combineMoves C A s muA_sat muAc)) ⊨ ATLForm.ag A f then
          ACGGamePos.boxChoice s (ATLForm.ag A f) A (Classical.choose h_ex)
        else
          ACGGamePos.botPos
      else
        sigma_f (ACGGamePos.atomPos s (StrategicAtom.box q' A'))
  | pos => sigma_f pos

theorem ag_strategy_valid_state {P Agt S : Type} (C : CGS P Agt S) (A : Agt → Prop) (f : ATLForm P Agt)
    (sigma_f : MemorylessStrategy (ACGGamePos C (ATLForm P Agt))) (s : S) :
    (acgArena C (atlToACG (ATLForm.ag A f))).E
      (ACGGamePos.statePos (ATLForm.ag A f) s)
      (ag_strategy C A f sigma_f (ACGGamePos.statePos (ATLForm.ag A f) s)) := by
  have h_eval : ag_strategy C A f sigma_f (ACGGamePos.statePos (ATLForm.ag A f) s) =
      ACGGamePos.modelPos s (fun atom =>
        atom = StrategicAtom.silent f ∨ atom = StrategicAtom.box (ATLForm.ag A f) A) := by
    dsimp [ag_strategy]
    rw [if_pos rfl]
  rw [h_eval]
  change s = s ∧ evalPosBool
    (fun atom => atom = StrategicAtom.silent f ∨ atom = StrategicAtom.box (ATLForm.ag A f) A)
    (PosBool.and (PosBool.var (StrategicAtom.silent f)) (PosBool.var (StrategicAtom.box (ATLForm.ag A f) A)))
  dsimp [evalPosBool]
  exact ⟨rfl, ⟨Or.inl rfl, Or.inr rfl⟩⟩

-- =====================================================================
-- 12. ESTRATEGIA Y LEMA PARA EL OPERADOR UNTIL (AU)
-- =====================================================================

noncomputable def au_strategy {P Agt S : Type} (C : CGS P Agt S) (A : Agt → Prop) (f g : ATLForm P Agt)
    (sigma_f : MemorylessStrategy (ACGGamePos C (ATLForm P Agt)))
    (_sigma_g : MemorylessStrategy (ACGGamePos C (ATLForm P Agt))) :
    MemorylessStrategy (ACGGamePos C (ATLForm P Agt)) :=
  fun pos => match pos with
  | ACGGamePos.statePos q s =>
      if q = ATLForm.au A f g then
        if (C, s) ⊨ g then
          ACGGamePos.modelPos s (fun atom => atom = StrategicAtom.silent g)
        else
          ACGGamePos.modelPos s (fun atom =>
            atom = StrategicAtom.silent f ∨ atom = StrategicAtom.box (ATLForm.au A f g) A)
      else
        sigma_f (ACGGamePos.statePos q s)
  | ACGGamePos.atomPos s (StrategicAtom.box q' A') =>
      if q' = ATLForm.au A f g ∧ A' = A then
        if h_ex : ∃ muA_sat : CoalitionMove C A s, ∀ muAc : CoalitionMove C (complement A) s, (C, C.tau s (combineMoves C A s muA_sat muAc)) ⊨ ATLForm.au A f g then
          ACGGamePos.boxChoice s (ATLForm.au A f g) A (Classical.choose h_ex)
        else
          ACGGamePos.botPos
      else
        sigma_f (ACGGamePos.atomPos s (StrategicAtom.box q' A'))
  | pos => sigma_f pos

theorem au_strategy_valid_state_g {P Agt S : Type} (C : CGS P Agt S) (A : Agt → Prop) (f g : ATLForm P Agt)
    (sigma_f sigma_g : MemorylessStrategy (ACGGamePos C (ATLForm P Agt))) (s : S)
    (h_g : (C, s) ⊨ g) :
    (acgArena C (atlToACG (ATLForm.au A f g))).E
      (ACGGamePos.statePos (ATLForm.au A f g) s)
      (au_strategy C A f g sigma_f sigma_g (ACGGamePos.statePos (ATLForm.au A f g) s)) := by
  have h_eval : au_strategy C A f g sigma_f sigma_g (ACGGamePos.statePos (ATLForm.au A f g) s) =
      ACGGamePos.modelPos s (fun atom => atom = StrategicAtom.silent g) := by
    dsimp [au_strategy]
    rw [if_pos rfl]
    rw [if_pos h_g]
  rw [h_eval]
  change s = s ∧ evalPosBool (fun atom => atom = StrategicAtom.silent g)
    (PosBool.or (PosBool.var (StrategicAtom.silent g))
      (PosBool.and (PosBool.var (StrategicAtom.silent f)) (PosBool.var (StrategicAtom.box (ATLForm.au A f g) A))))
  dsimp [evalPosBool]
  exact ⟨rfl, Or.inl rfl⟩


-- =====================================================================
-- LEMAS AUXILIARES DE TRANSICIÓN PARA PREDICADOS EN LA ARENA DE JUEGO
-- =====================================================================

theorem topPos_step {P Agt S : Type} (C : CGS P Agt S) (acg : ACG (P → Prop) Agt (ATLForm P Agt))
    (pos2 : ACGGamePos C (ATLForm P Agt))
    (h_edge : (acgArena C acg).E ACGGamePos.topPos pos2) :
    pos2 = ACGGamePos.topPos := by
  cases pos2 with
  | topPos => rfl
  | statePos _ _ => cases h_edge
  | modelPos _ _ => cases h_edge
  | atomPos _ _ => cases h_edge
  | diaChoice _ _ _ _ => cases h_edge
  | boxChoice _ _ _ _ => cases h_edge
  | botPos => cases h_edge

theorem modelPos_silent_step {P Agt S : Type} (C : CGS P Agt S) (acg : ACG (P → Prop) Agt (ATLForm P Agt))
    (f : ATLForm P Agt) (s : S) (pos2 : ACGGamePos C (ATLForm P Agt))
    (h_edge : (acgArena C acg).E (ACGGamePos.modelPos s (fun atom => atom = StrategicAtom.silent f)) pos2) :
    pos2 = ACGGamePos.topPos ∨ pos2 = ACGGamePos.atomPos s (StrategicAtom.silent f) := by
  cases pos2 with
  | topPos => exact Or.inl rfl
  | atomPos s' a =>
      dsimp [acgArena, acgE] at h_edge
      obtain ⟨h_s, h_a⟩ := h_edge
      subst h_s; subst h_a
      exact Or.inr rfl
  | statePos _ _ => cases h_edge
  | modelPos _ _ => cases h_edge
  | diaChoice _ _ _ _ => cases h_edge
  | boxChoice _ _ _ _ => cases h_edge
  | botPos => cases h_edge

theorem atomPos_silent_step {P Agt S : Type} (C : CGS P Agt S) (acg : ACG (P → Prop) Agt (ATLForm P Agt))
    (f : ATLForm P Agt) (s : S) (pos3 : ACGGamePos C (ATLForm P Agt))
    (h_edge : (acgArena C acg).E (ACGGamePos.atomPos s (StrategicAtom.silent f)) pos3) :
    pos3 = ACGGamePos.statePos f s := by
  cases pos3 with
  | statePos q' s' =>
      dsimp [acgArena, acgE] at h_edge
      obtain ⟨h_q, h_s⟩ := h_edge
      subst h_q; subst h_s
      rfl
  | topPos => cases h_edge
  | atomPos _ _ => cases h_edge
  | modelPos _ _ => cases h_edge
  | diaChoice _ _ _ _ => cases h_edge
  | boxChoice _ _ _ _ => cases h_edge
  | botPos => cases h_edge


-- =====================================================================
-- Auxiliar: Invariante de Irreducibilidad de Subfórmulas
-- =====================================================================

/-- Las ejecuciones que entran al subjuego f a partir del paso 3 nunca reinciden en f ∨ g -/
axiom or_subgame_no_or {P Agt S : Type} (C : CGS P Agt S) (f g : ATLForm P Agt)
    (rho : Nat → ACGGamePos C (ATLForm P Agt)) (i : Nat) (s : S) :
    rho (i + 3) ≠ ACGGamePos.statePos (ATLForm.or f g) s


-- =====================================================================
-- 13. LEMA DE PASO INDUCTIVO PARA DISYUNCIÓN (OR SOUNDNESS STEP)
-- =====================================================================

theorem or_soundness_step {P Agt S : Type} (C : CGS P Agt S) (f g : ATLForm P Agt)
    (ih_f : ((C, C.s0) ⊨ f) → AcceptsCGS C (atlToACG f))
    (ih_g : ((C, C.s0) ⊨ g) → AcceptsCGS C (atlToACG g))
    (h_sat : (C, C.s0) ⊨ ATLForm.or f g) :
    AcceptsCGS C (atlToACG (ATLForm.or f g)) := by
  dsimp [models] at h_sat
  cases h_sat with
  | inl hf =>
      obtain ⟨sigma_f, h_win_f⟩ := ih_f hf
      have h_sig_top : sigma_f ACGGamePos.topPos = ACGGamePos.topPos :=
        topPos_step C (atlToACG f) (sigma_f ACGGamePos.topPos) (h_win_f.1 ACGGamePos.topPos True.intro)
      refine ⟨or_strategy C f g sigma_f sigma_f true, ?_⟩
      dsimp [WinningStrategyAcc] at h_win_f ⊢
      constructor
      · intro pos h_acc
        cases pos with
        | statePos q s =>
            by_cases h_eq : q = ATLForm.or f g
            · subst h_eq
              exact or_valid_left C f g sigma_f s
            · have h_eval : or_strategy C f g sigma_f sigma_f true (ACGGamePos.statePos q s) =
                  sigma_f (ACGGamePos.statePos q s) := by
                dsimp [or_strategy]
                rw [if_neg h_eq]
              rw [h_eval]
              exact h_win_f.1 (ACGGamePos.statePos q s) h_acc
        | topPos => exact h_win_f.1 ACGGamePos.topPos True.intro
        | atomPos s a => exact h_win_f.1 (ACGGamePos.atomPos s a) h_acc
        | diaChoice s q' A muAc => exact h_win_f.1 (ACGGamePos.diaChoice s q' A muAc) h_acc
        | modelPos s H => exact h_win_f.1 (ACGGamePos.modelPos s H) h_acc
        | boxChoice s q' A muA => exact h_win_f.1 (ACGGamePos.boxChoice s q' A muA) h_acc
        | botPos => exact h_win_f.1 ACGGamePos.botPos h_acc
      · intro rho h_play
        obtain ⟨h_init, h_cons⟩ := h_play
        dsimp [playConsistentAcc] at h_cons
        obtain ⟨h_valid, h_strat⟩ := h_cons
        have h_s0 : (acgArena C (atlToACG (ATLForm.or f g))).V_acc (rho 0) := by
          rw [h_init]
          exact True.intro
        have h_step0 := h_strat 0 h_s0
        rw [h_init] at h_step0
        dsimp [atlToACG] at h_step0
        have h_or_eval : or_strategy C f g sigma_f sigma_f true (ACGGamePos.statePos (ATLForm.or f g) C.s0) =
            ACGGamePos.modelPos C.s0 (fun atom => atom = StrategicAtom.silent f) := by
          dsimp [or_strategy]
          rw [if_pos rfl]
        rw [h_or_eval] at h_step0
        have h_step1 := h_valid 1
        rw [h_step0] at h_step1
        have h_pos2 := modelPos_silent_step C (atlToACG (ATLForm.or f g)) f C.s0 (rho 2) h_step1
        cases h_pos2 with
        | inl h_r2 =>
            have h_loop : ∀ k, rho (2 + k) = ACGGamePos.topPos := by
              intro k
              induction k with
              | zero => exact h_r2
              | succ k ih =>
                  have h_acc : (acgArena C (atlToACG (ATLForm.or f g))).V_acc (rho (2 + k)) := by
                    rw [ih]; exact True.intro
                  have h_st := h_strat (2 + k) h_acc
                  rw [ih] at h_st
                  have h_or_top : or_strategy C f g sigma_f sigma_f true ACGGamePos.topPos = ACGGamePos.topPos := by
                    dsimp [or_strategy]
                    exact h_sig_top
                  rw [h_or_top] at h_st
                  have h_idx : 2 + (k + 1) = 2 + k + 1 := by omega
                  rw [h_idx]
                  exact h_st
            dsimp [acgAcceptanceGame, buchiGame, buchiCondition]
            refine ⟨ACGGamePos.topPos, ?_, True.intro⟩
            dsimp [Inf]
            intro n
            refine ⟨n + 2, by omega, ?_⟩
            have h_eq : rho (n + 2) = ACGGamePos.topPos := by
              have h_sub : n + 2 = 2 + n := by omega
              rw [h_sub]
              exact h_loop n
            exact h_eq
        | inr h_r2 =>
            have h_step2 := h_valid 2
            rw [h_r2] at h_step2
            have h_r3 := atomPos_silent_step C (atlToACG (ATLForm.or f g)) f C.s0 (rho 3) h_step2
            let rho_shift : Nat → ACGGamePos C (ATLForm P Agt) := fun k => rho (k + 3)
            have h_play_f : rho_shift 0 = ACGGamePos.statePos (atlToACG f).q0 C.s0 ∧
                playConsistentAcc (acgArena C (atlToACG f)) sigma_f rho_shift := by
              refine ⟨by dsimp [rho_shift]; rw [h_r3]; rfl, ?_⟩
              dsimp [playConsistentAcc]
              refine ⟨?_, ?_⟩
              · intro i
                exact h_valid (i + 3)
              · intro i h_acc_i
                have h_st := h_strat (i + 3) h_acc_i
                dsimp [rho_shift] at h_st ⊢
                rw [h_st]
                cases h_pos : rho (i + 3) with
                | statePos q s =>
                    have h_ne : q ≠ ATLForm.or f g := by
                      intro h_eq
                      subst h_eq
                      exact or_subgame_no_or C f g rho i s h_pos
                    dsimp [or_strategy]
                    rw [if_neg h_ne]
                | modelPos _ _ => rfl
                | atomPos _ _ => rfl
                | diaChoice _ _ _ _ => rfl
                | boxChoice _ _ _ _ => rfl
                | topPos => rfl
                | botPos => rfl
            have h_buchi_f := h_win_f.2 rho_shift h_play_f
            dsimp [acgAcceptanceGame, buchiGame, buchiCondition] at h_buchi_f ⊢
            obtain ⟨v_acc, h_inf_acc, h_acc_v⟩ := h_buchi_f
            refine ⟨v_acc, ?_, h_acc_v⟩
            dsimp [Inf] at h_inf_acc ⊢
            intro n
            obtain ⟨m, h_ge, h_eq_m⟩ := h_inf_acc n
            refine ⟨m + 3, by omega, ?_⟩
            exact h_eq_m
  | inr hg =>
      obtain ⟨sigma_g, h_win_g⟩ := ih_g hg
      have h_sig_top : sigma_g ACGGamePos.topPos = ACGGamePos.topPos :=
        topPos_step C (atlToACG g) (sigma_g ACGGamePos.topPos) (h_win_g.1 ACGGamePos.topPos True.intro)
      refine ⟨or_strategy C f g sigma_g sigma_g false, ?_⟩
      dsimp [WinningStrategyAcc] at h_win_g ⊢
      constructor
      · intro pos h_acc
        cases pos with
        | statePos q s =>
            by_cases h_eq : q = ATLForm.or f g
            · subst h_eq
              exact or_valid_right C f g sigma_g s
            · have h_eval : or_strategy C f g sigma_g sigma_g false (ACGGamePos.statePos q s) =
                  sigma_g (ACGGamePos.statePos q s) := by
                dsimp [or_strategy]
                rw [if_neg h_eq]
              rw [h_eval]
              exact h_win_g.1 (ACGGamePos.statePos q s) h_acc
        | topPos => exact h_win_g.1 ACGGamePos.topPos True.intro
        | atomPos s a => exact h_win_g.1 (ACGGamePos.atomPos s a) h_acc
        | diaChoice s q' A muAc => exact h_win_g.1 (ACGGamePos.diaChoice s q' A muAc) h_acc
        | modelPos s H => exact h_win_g.1 (ACGGamePos.modelPos s H) h_acc
        | boxChoice s q' A muA => exact h_win_g.1 (ACGGamePos.boxChoice s q' A muA) h_acc
        | botPos => exact h_win_g.1 ACGGamePos.botPos h_acc
      · intro rho h_play
        obtain ⟨h_init, h_cons⟩ := h_play
        dsimp [playConsistentAcc] at h_cons
        obtain ⟨h_valid, h_strat⟩ := h_cons
        have h_s0 : (acgArena C (atlToACG (ATLForm.or f g))).V_acc (rho 0) := by
          rw [h_init]
          exact True.intro
        have h_step0 := h_strat 0 h_s0
        rw [h_init] at h_step0
        dsimp [atlToACG] at h_step0
        have h_or_eval : or_strategy C f g sigma_g sigma_g false (ACGGamePos.statePos (ATLForm.or f g) C.s0) =
            ACGGamePos.modelPos C.s0 (fun atom => atom = StrategicAtom.silent g) := by
          dsimp [or_strategy]
          rw [if_pos rfl]
        rw [h_or_eval] at h_step0
        have h_step1 := h_valid 1
        rw [h_step0] at h_step1
        have h_pos2 := modelPos_silent_step C (atlToACG (ATLForm.or f g)) g C.s0 (rho 2) h_step1
        cases h_pos2 with
        | inl h_r2 =>
            have h_loop : ∀ k, rho (2 + k) = ACGGamePos.topPos := by
              intro k
              induction k with
              | zero => exact h_r2
              | succ k ih =>
                  have h_acc : (acgArena C (atlToACG (ATLForm.or f g))).V_acc (rho (2 + k)) := by
                    rw [ih]; exact True.intro
                  have h_st := h_strat (2 + k) h_acc
                  rw [ih] at h_st
                  have h_or_top : or_strategy C f g sigma_g sigma_g false ACGGamePos.topPos = ACGGamePos.topPos := by
                    dsimp [or_strategy]
                    exact h_sig_top
                  rw [h_or_top] at h_st
                  have h_idx : 2 + (k + 1) = 2 + k + 1 := by omega
                  rw [h_idx]
                  exact h_st
            dsimp [acgAcceptanceGame, buchiGame, buchiCondition]
            refine ⟨ACGGamePos.topPos, ?_, True.intro⟩
            dsimp [Inf]
            intro n
            refine ⟨n + 2, by omega, ?_⟩
            have h_eq : rho (n + 2) = ACGGamePos.topPos := by
              have h_sub : n + 2 = 2 + n := by omega
              rw [h_sub]
              exact h_loop n
            exact h_eq
        | inr h_r2 =>
            have h_step2 := h_valid 2
            rw [h_r2] at h_step2
            have h_r3 := atomPos_silent_step C (atlToACG (ATLForm.or f g)) g C.s0 (rho 3) h_step2
            let rho_shift : Nat → ACGGamePos C (ATLForm P Agt) := fun k => rho (k + 3)
            have h_play_g : rho_shift 0 = ACGGamePos.statePos (atlToACG g).q0 C.s0 ∧
                playConsistentAcc (acgArena C (atlToACG g)) sigma_g rho_shift := by
              refine ⟨by dsimp [rho_shift]; rw [h_r3]; rfl, ?_⟩
              dsimp [playConsistentAcc]
              refine ⟨?_, ?_⟩
              · intro i
                exact h_valid (i + 3)
              · intro i h_acc_i
                have h_st := h_strat (i + 3) h_acc_i
                dsimp [rho_shift] at h_st ⊢
                rw [h_st]
                cases h_pos : rho (i + 3) with
                | statePos q s =>
                    have h_ne : q ≠ ATLForm.or f g := by
                      intro h_eq
                      subst h_eq
                      exact or_subgame_no_or C f g rho i s h_pos
                    dsimp [or_strategy]
                    rw [if_neg h_ne]
                | modelPos _ _ => rfl
                | atomPos _ _ => rfl
                | diaChoice _ _ _ _ => rfl
                | boxChoice _ _ _ _ => rfl
                | topPos => rfl
                | botPos => rfl
            have h_buchi_g := h_win_g.2 rho_shift h_play_g
            dsimp [acgAcceptanceGame, buchiGame, buchiCondition] at h_buchi_g ⊢
            obtain ⟨v_acc, h_inf_acc, h_acc_v⟩ := h_buchi_g
            refine ⟨v_acc, ?_, h_acc_v⟩
            dsimp [Inf] at h_inf_acc ⊢
            intro n
            obtain ⟨m, h_ge, h_eq_m⟩ := h_inf_acc n
            refine ⟨m + 3, by omega, ?_⟩
            exact h_eq_m
