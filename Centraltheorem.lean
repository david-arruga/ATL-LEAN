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
-- 4. LEMA DE SOUNDNESS
-- =====================================================================

theorem atl_soundness {P Agt S : Type}
    (C : CGS P Agt S) (s0 : S) (phi : ATLForm P Agt)
    (h_accept : AcceptsCGS C (atlToACG phi)) : (C, s0) ⊨ phi := by
  induction phi generalizing s0 with
  | top =>
      trivial

  | bot =>
      obtain ⟨sigma, h_win⟩ := h_accept
      have h_valid := h_win.1 (ACGGamePos.statePos ATLForm.bot s0) trivial
      obtain ⟨H, _, h_eval⟩ := acgE_state_inv h_valid
      cases h_eval

  | prop p =>
      by_cases h_p : C.labeling s0 p
      · exact h_p
      · obtain ⟨sigma, h_win⟩ := h_accept
        have h_valid := h_win.1 (ACGGamePos.statePos (ATLForm.prop p) s0) trivial
        obtain ⟨H, _, h_eval⟩ := acgE_state_inv h_valid
        dsimp [atlToACG, atl_delta, evalPosBool] at h_eval
        rw [if_neg h_p] at h_eval
        cases h_eval

  | neg f ih =>
      intro h_f
      obtain ⟨sigma_neg, h_win_neg⟩ := h_accept
      have h_valid_neg := h_win_neg.1 (ACGGamePos.statePos (ATLForm.neg f) s0) trivial
      obtain ⟨H_neg, _, h_eval_neg⟩ := acgE_state_inv h_valid_neg
      sorry

  | or f g ih_f ih_g =>
      obtain ⟨sigma, h_win⟩ := h_accept
      have h_valid := h_win.1 (ACGGamePos.statePos (ATLForm.or f g) s0) trivial
      obtain ⟨H, _, h_eval⟩ := acgE_state_inv h_valid
      dsimp [atlToACG, atl_delta, evalPosBool] at h_eval
      rcases h_eval with h_silent_f | h_silent_g
      · left
        apply ih_f s0
        refine ⟨sigma, ?_⟩
        sorry
      · right
        apply ih_g s0
        refine ⟨sigma, ?_⟩
        sorry

  | ax A f ih =>
      obtain ⟨sigma, h_win⟩ := h_accept
      have h_valid_state := h_win.1 (ACGGamePos.statePos (ATLForm.ax A f) s0) trivial
      obtain ⟨H, _, h_eval⟩ := acgE_state_inv h_valid_state
      dsimp [atlToACG, atl_delta, evalPosBool] at h_eval
      have h_valid_box := h_win.1 (ACGGamePos.atomPos s0 (StrategicAtom.box f A)) trivial
      obtain ⟨muA, h_box_pos⟩ := acgE_box_inv h_valid_box
      refine ⟨muA, ?_⟩
      intro s' h_trans
      apply ih s'
      refine ⟨sigma, ?_⟩
      sorry

  | ag A f ih =>
      obtain ⟨sigma, h_win⟩ := h_accept
      have h_valid_state := h_win.1 (ACGGamePos.statePos (ATLForm.ag A f) s0) trivial
      obtain ⟨H, _, h_eval⟩ := acgE_state_inv h_valid_state
      dsimp [atlToACG, atl_delta, evalPosBool] at h_eval
      rcases h_eval with ⟨h_silent_f, h_box_ag⟩
      let stratA : Strategy C A := fun history h_ne =>
        Classical.choose (acgE_box_inv (h_win.1 (ACGGamePos.atomPos (history.getLast h_ne) (StrategicAtom.box (ATLForm.ag A f) A)) trivial))
      refine ⟨stratA, ?_⟩
      sorry

  | au A f g ih_f ih_g =>
      obtain ⟨sigma, h_win⟩ := h_accept
      have h_valid_state := h_win.1 (ACGGamePos.statePos (ATLForm.au A f g) s0) trivial
      obtain ⟨H, _, h_eval⟩ := acgE_state_inv h_valid_state
      dsimp [atlToACG, atl_delta, evalPosBool] at h_eval
      let stratA : Strategy C A := fun history h_ne =>
        Classical.choose (acgE_box_inv (h_win.1 (ACGGamePos.atomPos (history.getLast h_ne) (StrategicAtom.box (ATLForm.au A f g) A)) trivial))
      rcases h_eval with h_g | ⟨h_f, h_box_au⟩
      · refine ⟨stratA, ?_⟩
        sorry
      · refine ⟨stratA, ?_⟩
        sorry

-- =====================================================================
-- LEMA PUENTE: Lógica ATL (moveOutcome) ↔ Autómata ACG (combineMoves)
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
-- 5. LEMA DE COMPLETENESS
-- =====================================================================

theorem atl_completeness {P Agt S : Type}
    (C : CGS P Agt S) (s0 : S) (phi : ATLForm P Agt)
    (h_sat : (C, s0) ⊨ phi) : AcceptsCGS C (atlToACG phi) := by
  induction phi generalizing s0 with
  | top =>
      have h_delta_top : atl_delta (ATLForm.top (Agt := Agt)) (C.labeling s0) =
          (PosBool.top : PosBool (StrategicAtom (ATLForm P Agt) Agt)) := by
        dsimp [atl_delta]
      refine ⟨fun pos => match pos with
        | ACGGamePos.statePos q s =>
            if q = ATLForm.top then
              ACGGamePos.modelPos s (fun _ => False)
            else
              ACGGamePos.modelPos s (if h_ex : ∃ H, evalPosBool H (atl_delta q (C.labeling s)) then Classical.choose h_ex else fun _ => False)
        | ACGGamePos.atomPos s (StrategicAtom.box f' A') => ACGGamePos.boxChoice s f' A' sorry
        | ACGGamePos.atomPos s (StrategicAtom.diamond f' A') => ACGGamePos.diaChoice s f' A' sorry
        | ACGGamePos.diaChoice s f' A' _ => ACGGamePos.statePos f' s
        | _ => ACGGamePos.statePos ATLForm.top s0, ?_⟩
      constructor
      · intro pos h_acc
        cases pos with
        | statePos q s =>
            dsimp [acgAcceptanceGame, buchiGame, acgArena, acgE, atlToACG]
            by_cases h_eq : q = ATLForm.top
            · rw [if_pos h_eq, h_eq]
              dsimp [atl_delta, evalPosBool]
              refine ⟨rfl, trivial⟩
            · rw [if_neg h_eq]
              dsimp
              refine ⟨rfl, ?_⟩
              by_cases h_ex : ∃ H, evalPosBool H (atl_delta q (C.labeling s))
              · rw [dif_pos h_ex]
                exact Classical.choose_spec h_ex
              · rw [dif_neg h_ex]
                sorry
        | modelPos s H => cases h_acc
        | atomPos s a =>
            cases a with
            | silent f => cases h_acc
            | box f A =>
                dsimp [acgAcceptanceGame, buchiGame, acgArena, acgE]
                exact ⟨rfl, rfl, rfl⟩
            | diamond f A =>
                dsimp [acgAcceptanceGame, buchiGame, acgArena, acgE]
                exact ⟨rfl, rfl, rfl⟩
        | boxChoice s f A muA => cases h_acc
        | diaChoice s f A muAc =>
            dsimp [acgAcceptanceGame, buchiGame, acgArena, acgE]
            refine ⟨rfl, ?_⟩
            sorry
      · intro rho h_play
        obtain ⟨h_init, h_trans⟩ := h_play
        dsimp [playConsistentAcc] at h_trans
        obtain ⟨h_valid, h_strat⟩ := h_trans
        have h_s0 : (acgAcceptanceGame C (atlToACG (ATLForm.top (Agt := Agt)))).arena.V_acc (rho 0) := by
          rw [h_init]
          dsimp [acgAcceptanceGame, buchiGame, acgArena, atlToACG]
        have h_step0 := h_strat 0 h_s0
        rw [h_init] at h_step0
        dsimp [atlToACG] at h_step0
        rw [if_pos rfl] at h_step0
        have h_v1 := h_valid 1
        rw [h_step0] at h_v1
        cases h_r2 : rho 2 with
        | statePos _ _ => rw [h_r2] at h_v1; exact False.elim h_v1
        | modelPos _ _ => rw [h_r2] at h_v1; exact False.elim h_v1
        | atomPos _ _ => rw [h_r2] at h_v1; exact False.elim h_v1.2
        | boxChoice _ _ _ _ => rw [h_r2] at h_v1; exact False.elim h_v1
        | diaChoice _ _ _ _ => rw [h_r2] at h_v1; exact False.elim h_v1

  | bot =>
      exfalso
      exact h_sat

  | prop p =>
      have h_lbl : C.labeling s0 p := h_sat
      refine ⟨fun pos => match pos with
        | ACGGamePos.statePos q s =>
            if q = ATLForm.prop p then
              ACGGamePos.modelPos s (fun _ => False)
            else
              ACGGamePos.modelPos s (if h_ex : ∃ H, evalPosBool H (atl_delta q (C.labeling s)) then Classical.choose h_ex else fun _ => False)
        | ACGGamePos.atomPos s (StrategicAtom.box f' A') => ACGGamePos.boxChoice s f' A' sorry
        | ACGGamePos.atomPos s (StrategicAtom.diamond f' A') => ACGGamePos.diaChoice s f' A' sorry
        | ACGGamePos.diaChoice s f' A' _ => ACGGamePos.statePos f' s
        | _ => ACGGamePos.statePos (ATLForm.prop p) s0, ?_⟩
      constructor
      · intro pos h_acc
        cases pos with
        | statePos q s =>
            dsimp [acgAcceptanceGame, buchiGame, acgArena, acgE, atlToACG]
            by_cases h_eq : q = ATLForm.prop p
            · rw [if_pos h_eq, h_eq]
              dsimp [atl_delta]
              by_cases h_p : C.labeling s p
              · rw [if_pos h_p]
                dsimp [evalPosBool]
                refine ⟨rfl, trivial⟩
              · rw [if_neg h_p]
                dsimp [evalPosBool]
                sorry
            · rw [if_neg h_eq]
              dsimp
              refine ⟨rfl, ?_⟩
              by_cases h_ex : ∃ H, evalPosBool H (atl_delta q (C.labeling s))
              · rw [dif_pos h_ex]
                exact Classical.choose_spec h_ex
              · rw [dif_neg h_ex]
                sorry
        | modelPos s H => cases h_acc
        | atomPos s a =>
            cases a with
            | silent f => cases h_acc
            | box f A =>
                dsimp [acgAcceptanceGame, buchiGame, acgArena, acgE]
                exact ⟨rfl, rfl, rfl⟩
            | diamond f A =>
                dsimp [acgAcceptanceGame, buchiGame, acgArena, acgE]
                exact ⟨rfl, rfl, rfl⟩
        | boxChoice s f A muA => cases h_acc
        | diaChoice s f A muAc =>
            dsimp [acgAcceptanceGame, buchiGame, acgArena, acgE]
            refine ⟨rfl, ?_⟩
            sorry
      · intro rho h_play
        obtain ⟨h_init, h_trans⟩ := h_play
        dsimp [playConsistentAcc] at h_trans
        obtain ⟨h_valid, h_strat⟩ := h_trans
        have h_s0 : (acgAcceptanceGame C (atlToACG (ATLForm.prop p))).arena.V_acc (rho 0) := by
          rw [h_init]
          dsimp [acgAcceptanceGame, buchiGame, acgArena, atlToACG]
        have h_step0 := h_strat 0 h_s0
        rw [h_init] at h_step0
        dsimp [atlToACG] at h_step0
        rw [if_pos rfl] at h_step0
        have h_v1 := h_valid 1
        rw [h_step0] at h_v1
        cases h_r2 : rho 2 with
        | statePos _ _ => rw [h_r2] at h_v1; exact False.elim h_v1
        | modelPos _ _ => rw [h_r2] at h_v1; exact False.elim h_v1
        | atomPos _ _ => rw [h_r2] at h_v1; exact False.elim h_v1.2
        | boxChoice _ _ _ _ => rw [h_r2] at h_v1; exact False.elim h_v1
        | diaChoice _ _ _ _ => rw [h_r2] at h_v1; exact False.elim h_v1

  | neg f ih =>
      have h_not_sat : ¬ ((C, s0) ⊨ f) := h_sat
      refine ⟨fun pos => match pos with
        | ACGGamePos.statePos q s =>
            if q = ATLForm.neg f then
              ACGGamePos.modelPos s (fun _ => False)
            else
              ACGGamePos.modelPos s (if h_ex : ∃ H, evalPosBool H (atl_delta q (C.labeling s)) then Classical.choose h_ex else fun _ => False)
        | ACGGamePos.atomPos s (StrategicAtom.box f' A') => ACGGamePos.boxChoice s f' A' sorry
        | ACGGamePos.atomPos s (StrategicAtom.diamond f' A') => ACGGamePos.diaChoice s f' A' sorry
        | ACGGamePos.diaChoice s f' A' _ => ACGGamePos.statePos f' s
        | _ => ACGGamePos.statePos (ATLForm.neg f) s0, ?_⟩
      constructor
      · intro pos h_acc
        cases pos with
        | statePos q s =>
            dsimp [acgAcceptanceGame, buchiGame, acgArena, acgE, atlToACG]
            by_cases h_eq : q = ATLForm.neg f
            · rw [if_pos h_eq, h_eq]
              dsimp [atl_delta, evalPosBool]
              refine ⟨rfl, sorry⟩
            · rw [if_neg h_eq]
              dsimp
              refine ⟨rfl, ?_⟩
              by_cases h_ex : ∃ H, evalPosBool H (atl_delta q (C.labeling s))
              · rw [dif_pos h_ex]
                exact Classical.choose_spec h_ex
              · rw [dif_neg h_ex]
                sorry
        | modelPos s H => cases h_acc
        | atomPos s a =>
            cases a with
            | silent f' => cases h_acc
            | box f' A =>
                dsimp [acgAcceptanceGame, buchiGame, acgArena, acgE]
                exact ⟨rfl, rfl, rfl⟩
            | diamond f' A =>
                dsimp [acgAcceptanceGame, buchiGame, acgArena, acgE]
                exact ⟨rfl, rfl, rfl⟩
        | boxChoice s f' A muA => cases h_acc
        | diaChoice s f' A muAc =>
            dsimp [acgAcceptanceGame, buchiGame, acgArena, acgE]
            refine ⟨rfl, ?_⟩
            sorry
      · intro rho h_play
        obtain ⟨h_init, h_trans⟩ := h_play
        dsimp [playConsistentAcc] at h_trans
        obtain ⟨h_valid, h_strat⟩ := h_trans
        have h_s0 : (acgAcceptanceGame C (atlToACG (ATLForm.neg f))).arena.V_acc (rho 0) := by
          rw [h_init]
          dsimp [acgAcceptanceGame, buchiGame, acgArena, atlToACG]
        have h_step0 := h_strat 0 h_s0
        rw [h_init] at h_step0
        dsimp [atlToACG] at h_step0
        rw [if_pos rfl] at h_step0
        have h_v1 := h_valid 1
        rw [h_step0] at h_v1
        cases h_r2 : rho 2 with
        | statePos _ _ => rw [h_r2] at h_v1; exact False.elim h_v1
        | modelPos _ _ => rw [h_r2] at h_v1; exact False.elim h_v1
        | atomPos _ _ => rw [h_r2] at h_v1; exact False.elim h_v1.2
        | boxChoice _ _ _ _ => rw [h_r2] at h_v1; exact False.elim h_v1
        | diaChoice _ _ _ _ => rw [h_r2] at h_v1; exact False.elim h_v1

  | or f g ih_f ih_g =>
      rcases h_sat with h_f | h_g
      · obtain ⟨sigma_f, h_win_f⟩ := ih_f s0 h_f
        refine ⟨fun pos => match pos with
          | ACGGamePos.statePos phi s =>
              if phi = ATLForm.or f g then
                ACGGamePos.modelPos s (fun atom => atom = StrategicAtom.silent f)
              else
                sigma_f (ACGGamePos.statePos phi s)
          | ACGGamePos.atomPos s (StrategicAtom.box f' A') => ACGGamePos.boxChoice s f' A' sorry
          | ACGGamePos.atomPos s (StrategicAtom.diamond f' A') => ACGGamePos.diaChoice s f' A' sorry
          | ACGGamePos.diaChoice s f' A' _ => ACGGamePos.statePos f' s
          | _ => sigma_f pos, ?_⟩
        constructor
        · intro pos h_acc
          cases pos with
          | statePos q s =>
              dsimp [acgAcceptanceGame, buchiGame, acgArena, acgE, atlToACG]
              by_cases h_eq : q = ATLForm.or f g
              · rw [if_pos h_eq, h_eq]
                dsimp [atl_delta, evalPosBool]
                refine ⟨rfl, ?_⟩
                left; rfl
              · rw [if_neg h_eq]
                exact h_win_f.1 (ACGGamePos.statePos q s) h_acc
          | modelPos s H => cases h_acc
          | atomPos s a =>
              cases a with
              | silent f' => cases h_acc
              | box f' A =>
                  dsimp [acgAcceptanceGame, buchiGame, acgArena, acgE]
                  exact ⟨rfl, rfl, rfl⟩
              | diamond f' A =>
                  dsimp [acgAcceptanceGame, buchiGame, acgArena, acgE]
                  exact ⟨rfl, rfl, rfl⟩
          | boxChoice s f' A muA => cases h_acc
          | diaChoice s f' A muAc =>
              dsimp [acgAcceptanceGame, buchiGame, acgArena, acgE]
              refine ⟨rfl, ?_⟩
              sorry
        · intro rho h_play
          obtain ⟨h_init, h_trans⟩ := h_play
          dsimp [playConsistentAcc] at h_trans
          obtain ⟨h_valid, h_strat⟩ := h_trans
          have h_s0 : (acgAcceptanceGame C (atlToACG (ATLForm.or f g))).arena.V_acc (rho 0) := by
            rw [h_init]
            dsimp [acgAcceptanceGame, buchiGame, acgArena, atlToACG]
          have h_step0 := h_strat 0 h_s0
          rw [h_init] at h_step0
          dsimp [atlToACG] at h_step0
          rw [if_pos rfl] at h_step0
          have h_v1 := h_valid 1
          rw [h_step0] at h_v1
          cases h_r2 : rho 2 with
          | statePos _ _ => rw [h_r2] at h_v1; exact False.elim h_v1
          | modelPos _ _ => rw [h_r2] at h_v1; exact False.elim h_v1
          | atomPos s a =>
              rw [h_r2] at h_v1
              have h_s := h_v1.1
              have h_a := h_v1.2
              rw [← h_s, h_a] at h_r2
              have h_v2 := h_valid 2
              rw [h_r2] at h_v2
              cases h_r3 : rho 3 with
              | statePos q' s' =>
                  rw [h_r3] at h_v2
                  have ⟨h_q', h_s'⟩ := h_v2
                  cases h_q'
                  cases h_s'
                  dsimp [acgAcceptanceGame, buchiGame, acgBuchiSet]
                  sorry
              | modelPos _ _ => rw [h_r3] at h_v2; exact False.elim h_v2
              | atomPos _ _ => rw [h_r3] at h_v2; exact False.elim h_v2
              | boxChoice _ _ _ _ => rw [h_r3] at h_v2; exact False.elim h_v2
              | diaChoice _ _ _ _ => rw [h_r3] at h_v2; exact False.elim h_v2
          | boxChoice _ _ _ _ => rw [h_r2] at h_v1; exact False.elim h_v1
          | diaChoice _ _ _ _ => rw [h_r2] at h_v1; exact False.elim h_v1

      · obtain ⟨sigma_g, h_win_g⟩ := ih_g s0 h_g
        refine ⟨fun pos => match pos with
          | ACGGamePos.statePos phi s =>
              if phi = ATLForm.or f g then
                ACGGamePos.modelPos s (fun atom => atom = StrategicAtom.silent g)
              else
                sigma_g (ACGGamePos.statePos phi s)
          | ACGGamePos.atomPos s (StrategicAtom.box f' A') => ACGGamePos.boxChoice s f' A' sorry
          | ACGGamePos.atomPos s (StrategicAtom.diamond f' A') => ACGGamePos.diaChoice s f' A' sorry
          | ACGGamePos.diaChoice s f' A' _ => ACGGamePos.statePos f' s
          | _ => sigma_g pos, ?_⟩
        constructor
        · intro pos h_acc
          cases pos with
          | statePos q s =>
              dsimp [acgAcceptanceGame, buchiGame, acgArena, acgE, atlToACG]
              by_cases h_eq : q = ATLForm.or f g
              · rw [if_pos h_eq, h_eq]
                dsimp [atl_delta, evalPosBool]
                refine ⟨rfl, ?_⟩
                right; rfl
              · rw [if_neg h_eq]
                exact h_win_g.1 (ACGGamePos.statePos q s) h_acc
          | modelPos s H => cases h_acc
          | atomPos s a =>
              cases a with
              | silent f' => cases h_acc
              | box f' A =>
                  dsimp [acgAcceptanceGame, buchiGame, acgArena, acgE]
                  exact ⟨rfl, rfl, rfl⟩
              | diamond f' A =>
                  dsimp [acgAcceptanceGame, buchiGame, acgArena, acgE]
                  exact ⟨rfl, rfl, rfl⟩
          | boxChoice s f' A muA => cases h_acc
          | diaChoice s f' A muAc =>
              dsimp [acgAcceptanceGame, buchiGame, acgArena, acgE]
              refine ⟨rfl, ?_⟩
              sorry
        · intro rho h_play
          obtain ⟨h_init, h_trans⟩ := h_play
          dsimp [playConsistentAcc] at h_trans
          obtain ⟨h_valid, h_strat⟩ := h_trans
          have h_s0 : (acgAcceptanceGame C (atlToACG (ATLForm.or f g))).arena.V_acc (rho 0) := by
            rw [h_init]
            dsimp [acgAcceptanceGame, buchiGame, acgArena, atlToACG]
          have h_step0 := h_strat 0 h_s0
          rw [h_init] at h_step0
          dsimp [atlToACG] at h_step0
          rw [if_pos rfl] at h_step0
          have h_v1 := h_valid 1
          rw [h_step0] at h_v1
          cases h_r2 : rho 2 with
          | statePos _ _ => rw [h_r2] at h_v1; exact False.elim h_v1
          | modelPos _ _ => rw [h_r2] at h_v1; exact False.elim h_v1
          | atomPos s a =>
              rw [h_r2] at h_v1
              have h_s := h_v1.1
              have h_a := h_v1.2
              rw [← h_s, h_a] at h_r2
              have h_v2 := h_valid 2
              rw [h_r2] at h_v2
              cases h_r3 : rho 3 with
              | statePos q' s' =>
                  rw [h_r3] at h_v2
                  have ⟨h_q', h_s'⟩ := h_v2
                  cases h_q'
                  cases h_s'
                  dsimp [acgAcceptanceGame, buchiGame, acgBuchiSet]
                  sorry
              | modelPos _ _ => rw [h_r3] at h_v2; exact False.elim h_v2
              | atomPos _ _ => rw [h_r3] at h_v2; exact False.elim h_v2
              | boxChoice _ _ _ _ => rw [h_r3] at h_v2; exact False.elim h_v2
              | diaChoice _ _ _ _ => rw [h_r3] at h_v2; exact False.elim h_v2
          | boxChoice _ _ _ _ => rw [h_r2] at h_v1; exact False.elim h_v1
          | diaChoice _ _ _ _ => rw [h_r2] at h_v1; exact False.elim h_v1

  | ax A f ih =>
      have h_sat_game := (ax_sem_to_game C s0 A f).mp h_sat
      refine ⟨fun pos => match pos with
        | ACGGamePos.statePos q s =>
            if q = ATLForm.ax A f then
              ACGGamePos.modelPos s (fun atom => atom = StrategicAtom.box f A)
            else
              ACGGamePos.modelPos s (if h_ex : ∃ H, evalPosBool H (atl_delta q (C.labeling s)) then Classical.choose h_ex else fun _ => False)
        | ACGGamePos.atomPos s (StrategicAtom.box f' A') =>
            if f' = f ∧ A' = A then
              ACGGamePos.boxChoice s f A (if h_ex : ∃ muA_sat : CoalitionMove C A s, ∀ muAc : CoalitionMove C (complement A) s, (C, C.tau s (combineMoves C A s muA_sat muAc)) ⊨ f then Classical.choose h_ex else sorry)
            else
              ACGGamePos.boxChoice s f' A' sorry
        | ACGGamePos.atomPos s (StrategicAtom.diamond f' A') => ACGGamePos.diaChoice s f' A' sorry
        | ACGGamePos.diaChoice s f' A' _ => ACGGamePos.statePos f' s
        | _ => ACGGamePos.statePos (ATLForm.ax A f) s0, ?_⟩
      constructor
      · intro pos h_acc
        cases pos with
        | statePos q s =>
            dsimp [acgAcceptanceGame, buchiGame, acgArena, acgE, atlToACG]
            by_cases h_eq : q = ATLForm.ax A f
            · rw [if_pos h_eq, h_eq]
              dsimp [atl_delta, evalPosBool]
              refine ⟨rfl, rfl⟩
            · rw [if_neg h_eq]
              dsimp
              refine ⟨rfl, ?_⟩
              by_cases h_ex : ∃ H, evalPosBool H (atl_delta q (C.labeling s))
              · rw [dif_pos h_ex]
                exact Classical.choose_spec h_ex
              · rw [dif_neg h_ex]
                sorry
        | modelPos s H => cases h_acc
        | atomPos s a =>
            cases a with
            | silent f' => cases h_acc
            | box f' A' =>
                dsimp [acgAcceptanceGame, buchiGame, acgArena, atlToACG]
                by_cases h_cond : f' = f ∧ A' = A
                · rw [if_pos h_cond]
                  dsimp [acgE]
                  exact ⟨rfl, h_cond.1, h_cond.2⟩
                · rw [if_neg h_cond]
                  dsimp [acgE]
                  exact ⟨rfl, rfl, rfl⟩
            | diamond f' A' =>
                dsimp [acgAcceptanceGame, buchiGame, acgArena, acgE]
                exact ⟨rfl, rfl, rfl⟩
        | boxChoice s f' A' muA' => cases h_acc
        | diaChoice s f' A' muAc =>
            dsimp [acgAcceptanceGame, buchiGame, acgArena, acgE]
            refine ⟨rfl, ?_⟩
            sorry
      · intro rho h_play
        obtain ⟨h_init, h_trans⟩ := h_play
        dsimp [playConsistentAcc] at h_trans
        obtain ⟨h_valid, h_strat⟩ := h_trans
        have h_s0 : (acgAcceptanceGame C (atlToACG (ATLForm.ax A f))).arena.V_acc (rho 0) := by
          rw [h_init]
          dsimp [acgAcceptanceGame, buchiGame, acgArena, atlToACG]
        have h_step0 := h_strat 0 h_s0
        rw [h_init] at h_step0
        dsimp [atlToACG] at h_step0
        rw [if_pos rfl] at h_step0
        have h_v1 := h_valid 1
        rw [h_step0] at h_v1
        cases h_r2 : rho 2 with
        | statePos _ _ => rw [h_r2] at h_v1; exact False.elim h_v1
        | modelPos _ _ => rw [h_r2] at h_v1; exact False.elim h_v1
        | atomPos s a =>
            rw [h_r2] at h_v1
            have h_s := h_v1.1
            have h_a := h_v1.2
            subst h_s h_a
            have h_s2 : (acgAcceptanceGame C (atlToACG (ATLForm.ax A f))).arena.V_acc (rho 2) := by
              rw [h_r2]
              dsimp [acgAcceptanceGame, buchiGame, acgArena, atlToACG]
            have h_step2 := h_strat 2 h_s2
            rw [h_r2] at h_step2
            dsimp [atlToACG] at h_step2
            split at h_step2
            next h_cond =>
              split at h_step2
              next h_ex =>
                have h_v3 := h_valid 3
                rw [h_step2] at h_v3
                cases h_r4 : rho 4 with
                | statePos q'' s'' =>
                    rw [h_r4] at h_v3
                    have h_q'' := h_v3.1
                    obtain ⟨muAc, h_s''⟩ := h_v3.2
                    cases h_q''
                    have h_sat_next : (C, s'') ⊨ f := by
                      rw [h_s'']
                      exact Classical.choose_spec h_ex muAc
                    obtain ⟨sigma_f, h_win_f⟩ := ih s'' h_sat_next
                    dsimp [acgAcceptanceGame, buchiGame, acgBuchiSet]
                    sorry
                | modelPos _ _ => rw [h_r4] at h_v3; exact False.elim h_v3
                | atomPos _ _ => rw [h_r4] at h_v3; exact False.elim h_v3
                | boxChoice _ _ _ _ => rw [h_r4] at h_v3; exact False.elim h_v3
                | diaChoice _ _ _ _ => rw [h_r4] at h_v3; exact False.elim h_v3
              next h_not_ex =>
                exact False.elim (h_not_ex h_sat_game)
            next h_not_cond =>
              exact False.elim (h_not_cond ⟨rfl, rfl⟩)

        | boxChoice _ _ _ _ => rw [h_r2] at h_v1; exact False.elim h_v1
        | diaChoice _ _ _ _ => rw [h_r2] at h_v1; exact False.elim h_v1

  | ag A f ih =>
      obtain ⟨stratA, h_paths⟩ := h_sat
      refine ⟨fun pos => match pos with
        | ACGGamePos.statePos q s =>
            if q = ATLForm.ag A f then
              ACGGamePos.modelPos s (fun atom => atom = StrategicAtom.silent f ∨ atom = StrategicAtom.box (ATLForm.ag A f) A)
            else
              ACGGamePos.modelPos s (if h_ex : ∃ H, evalPosBool H (atl_delta q (C.labeling s)) then Classical.choose h_ex else fun _ => False)
        | ACGGamePos.atomPos s (StrategicAtom.box f' A') =>
            if s = s0 ∧ f' = ATLForm.ag A f ∧ A' = A then
              ACGGamePos.boxChoice s0 (ATLForm.ag A f) A (stratA [s0] (List.cons_ne_nil s0 []))
            else
              ACGGamePos.boxChoice s f' A' sorry
        | ACGGamePos.atomPos s (StrategicAtom.diamond f' A') => ACGGamePos.diaChoice s f' A' sorry
        | ACGGamePos.diaChoice s f' A' _ => ACGGamePos.statePos f' s
        | _ => ACGGamePos.statePos (ATLForm.ag A f) s0, ?_⟩
      constructor
      · intro pos h_acc
        cases pos with
        | statePos q s =>
            dsimp [acgAcceptanceGame, buchiGame, acgArena, acgE, atlToACG]
            by_cases h_eq : q = ATLForm.ag A f
            · rw [if_pos h_eq, h_eq]
              dsimp [atl_delta, evalPosBool]
              refine ⟨rfl, ?_⟩
              constructor
              · left; rfl
              · right; rfl
            · rw [if_neg h_eq]
              dsimp
              refine ⟨rfl, ?_⟩
              by_cases h_ex : ∃ H, evalPosBool H (atl_delta q (C.labeling s))
              · rw [dif_pos h_ex]
                exact Classical.choose_spec h_ex
              · rw [dif_neg h_ex]
                sorry
        | modelPos s H => cases h_acc
        | atomPos s a =>
            cases a with
            | silent f' => cases h_acc
            | box f' A' =>
                dsimp [acgAcceptanceGame, buchiGame, acgArena, acgE]
                by_cases h_cond : s = s0 ∧ f' = ATLForm.ag A f ∧ A' = A
                · rw [if_pos h_cond]
                  dsimp
                  exact h_cond
                · rw [if_neg h_cond]
                  dsimp
                  exact ⟨rfl, rfl, rfl⟩
            | diamond f' A' =>
                dsimp [acgAcceptanceGame, buchiGame, acgArena, acgE]
                exact ⟨rfl, rfl, rfl⟩
        | boxChoice s f' A' muA' => cases h_acc
        | diaChoice s f' A' muAc =>
            dsimp [acgAcceptanceGame, buchiGame, acgArena, acgE]
            refine ⟨rfl, ?_⟩
            sorry
      · intro rho h_play
        obtain ⟨h_init, h_trans⟩ := h_play
        dsimp [playConsistentAcc] at h_trans
        obtain ⟨h_valid, h_strat⟩ := h_trans
        have h_s0 : (acgAcceptanceGame C (atlToACG (ATLForm.ag A f))).arena.V_acc (rho 0) := by
          rw [h_init]
          dsimp [acgAcceptanceGame, buchiGame, acgArena, atlToACG]
        have h_step0 := h_strat 0 h_s0
        rw [h_init] at h_step0
        dsimp [atlToACG] at h_step0
        rw [if_pos rfl] at h_step0
        have h_v1 := h_valid 1
        rw [h_step0] at h_v1
        cases h_r2 : rho 2 with
        | statePos _ _ => rw [h_r2] at h_v1; exact False.elim h_v1
        | modelPos _ _ => rw [h_r2] at h_v1; exact False.elim h_v1
        | atomPos s a =>
            rw [h_r2] at h_v1
            have h_s := h_v1.1
            have h_a := h_v1.2
            rw [← h_s] at h_r2
            rcases h_a with h_silent | h_box
            · rw [h_silent] at h_r2
              have h_v2 := h_valid 2
              rw [h_r2] at h_v2
              cases h_r3 : rho 3 with
              | statePos q' s' =>
                  rw [h_r3] at h_v2
                  have ⟨h_q', h_s'⟩ := h_v2
                  subst h_q' h_s'
                  dsimp [acgAcceptanceGame, buchiGame, acgBuchiSet]
                  sorry
              | modelPos _ _ => rw [h_r3] at h_v2; exact False.elim h_v2
              | atomPos _ _ => rw [h_r3] at h_v2; exact False.elim h_v2
              | boxChoice _ _ _ _ => rw [h_r3] at h_v2; exact False.elim h_v2
              | diaChoice _ _ _ _ => rw [h_r3] at h_v2; exact False.elim h_v2
            · rw [h_box] at h_r2
              have h_v2 := h_valid 2
              rw [h_r2] at h_v2
              cases h_r3 : rho 3 with
              | statePos _ _ => rw [h_r3] at h_v2; exact False.elim h_v2
              | modelPos _ _ => rw [h_r3] at h_v2; exact False.elim h_v2
              | atomPos _ _ => rw [h_r3] at h_v2; exact False.elim h_v2
              | boxChoice s' q' A' muA =>
                  rw [h_r3] at h_v2
                  have ⟨h_s', h_q', h_A'⟩ := h_v2
                  cases h_s'.symm
                  cases h_q'.symm
                  cases h_A'.symm
                  dsimp [acgAcceptanceGame, buchiGame, acgBuchiSet]
                  sorry
              | diaChoice _ _ _ _ => rw [h_r3] at h_v2; exact False.elim h_v2
        | boxChoice _ _ _ _ => rw [h_r2] at h_v1; exact False.elim h_v1
        | diaChoice _ _ _ _ => rw [h_r2] at h_v1; exact False.elim h_v1

  | au A f g ih_f ih_g =>
      obtain ⟨stratA, h_until⟩ := h_sat
      refine ⟨fun pos => match pos with
        | ACGGamePos.statePos q s =>
            if q = ATLForm.au A f g then
              ACGGamePos.modelPos s (fun atom => atom = StrategicAtom.silent g ∨ atom = StrategicAtom.silent f ∨ atom = StrategicAtom.box (ATLForm.au A f g) A)
            else
              ACGGamePos.modelPos s (if h_ex : ∃ H, evalPosBool H (atl_delta q (C.labeling s)) then Classical.choose h_ex else fun _ => False)
        | ACGGamePos.atomPos s (StrategicAtom.box f' A') =>
            if s = s0 ∧ f' = ATLForm.au A f g ∧ A' = A then
              ACGGamePos.boxChoice s0 (ATLForm.au A f g) A (stratA [s0] (List.cons_ne_nil s0 []))
            else
              ACGGamePos.boxChoice s f' A' sorry
        | ACGGamePos.atomPos s (StrategicAtom.diamond f' A') => ACGGamePos.diaChoice s f' A' sorry
        | ACGGamePos.diaChoice s f' A' _ => ACGGamePos.statePos f' s
        | _ => ACGGamePos.statePos (ATLForm.au A f g) s0, ?_⟩
      constructor
      · intro pos h_acc
        cases pos with
        | statePos q s =>
            dsimp [acgAcceptanceGame, buchiGame, acgArena, acgE, atlToACG]
            by_cases h_eq : q = ATLForm.au A f g
            · rw [if_pos h_eq, h_eq]
              dsimp [atl_delta, evalPosBool]
              refine ⟨rfl, ?_⟩
              left
              left; rfl
            · rw [if_neg h_eq]
              dsimp
              refine ⟨rfl, ?_⟩
              by_cases h_ex : ∃ H, evalPosBool H (atl_delta q (C.labeling s))
              · rw [dif_pos h_ex]
                exact Classical.choose_spec h_ex
              · rw [dif_neg h_ex]
                sorry
        | modelPos s H => cases h_acc
        | atomPos s a =>
            cases a with
            | silent f' => cases h_acc
            | box f' A' =>
                dsimp [acgAcceptanceGame, buchiGame, acgArena, acgE]
                by_cases h_cond : s = s0 ∧ f' = ATLForm.au A f g ∧ A' = A
                · rw [if_pos h_cond]
                  dsimp
                  exact h_cond
                · rw [if_neg h_cond]
                  dsimp
                  exact ⟨rfl, rfl, rfl⟩
            | diamond f' A' =>
                dsimp [acgAcceptanceGame, buchiGame, acgArena, acgE]
                exact ⟨rfl, rfl, rfl⟩
        | boxChoice s f' A' muA' => cases h_acc
        | diaChoice s f' A' muAc =>
            dsimp [acgAcceptanceGame, buchiGame, acgArena, acgE]
            refine ⟨rfl, ?_⟩
            sorry
      · intro rho h_play
        obtain ⟨h_init, h_trans⟩ := h_play
        dsimp [playConsistentAcc] at h_trans
        obtain ⟨h_valid, h_strat⟩ := h_trans
        have h_s0 : (acgAcceptanceGame C (atlToACG (ATLForm.au A f g))).arena.V_acc (rho 0) := by
          rw [h_init]
          dsimp [acgAcceptanceGame, buchiGame, acgArena, atlToACG]
        have h_step0 := h_strat 0 h_s0
        rw [h_init] at h_step0
        dsimp [atlToACG] at h_step0
        rw [if_pos rfl] at h_step0
        have h_v1 := h_valid 1
        rw [h_step0] at h_v1
        cases h_r2 : rho 2 with
        | statePos _ _ => rw [h_r2] at h_v1; exact False.elim h_v1
        | modelPos _ _ => rw [h_r2] at h_v1; exact False.elim h_v1
        | atomPos s a =>
            rw [h_r2] at h_v1
            have h_s := h_v1.1
            have h_a := h_v1.2
            rw [← h_s] at h_r2
            rcases h_a with h_silent | h_box
            · rw [h_silent] at h_r2
              have h_v2 := h_valid 2
              rw [h_r2] at h_v2
              cases h_r3 : rho 3 with
              | statePos q' s' =>
                  rw [h_r3] at h_v2
                  have ⟨h_q', h_s'⟩ := h_v2
                  subst h_q' h_s'
                  dsimp [acgAcceptanceGame, buchiGame, acgBuchiSet]
                  sorry
              | modelPos _ _ => rw [h_r3] at h_v2; exact False.elim h_v2
              | atomPos _ _ => rw [h_r3] at h_v2; exact False.elim h_v2
              | boxChoice _ _ _ _ => rw [h_r3] at h_v2; exact False.elim h_v2
              | diaChoice _ _ _ _ => rw [h_r3] at h_v2; exact False.elim h_v2
            · rcases h_f_or_box with h_f | h_box
              · rw [h_f] at h_r2
                have h_v2 := h_valid 2
                rw [h_r2] at h_v2
                cases h_r3 : rho 3 with
                | statePos q' s' =>
                    rw [h_r3] at h_v2
                    have ⟨h_q', h_s'⟩ := h_v2
                    subst h_q' h_s'
                    dsimp [acgAcceptanceGame, buchiGame, acgBuchiSet]
                    sorry
                | modelPos _ _ => rw [h_r3] at h_v2; exact False.elim h_v2
                | atomPos _ _ => rw [h_r3] at h_v2; exact False.elim h_v2
                | boxChoice _ _ _ _ => rw [h_r3] at h_v2; exact False.elim h_v2
                | diaChoice _ _ _ _ => rw [h_r3] at h_v2; exact False.elim h_v2
              · rw [h_box] at h_r2
                have h_v2 := h_valid 2
                rw [h_r2] at h_v2
                cases h_r3 : rho 3 with
                | statePos _ _ => rw [h_r3] at h_v2; exact False.elim h_v2
                | modelPos _ _ => rw [h_r3] at h_v2; exact False.elim h_v2
                | atomPos _ _ => rw [h_r3] at h_v2; exact False.elim h_v2
                | boxChoice s' q' A' muA =>
                    rw [h_r3] at h_v2
                    have ⟨h_s', h_q', h_A'⟩ := h_v2
                    cases h_s'.symm
                    cases h_q'.symm
                    cases h_A'.symm
                    dsimp [acgAcceptanceGame, buchiGame, acgBuchiSet]
                    sorry
                | diaChoice _ _ _ _ => rw [h_r3] at h_v2; exact False.elim h_v2
        | boxChoice _ _ _ _ => rw [h_r2] at h_v1; exact False.elim h_v1
        | diaChoice _ _ _ _ => rw [h_r2] at h_v1; exact False.elim h_v1



-- =====================================================================
-- 6. TEOREMA PRINCIPAL
-- =====================================================================

theorem main_theorem_atl_to_acg {P Agt S : Type}
    (C : CGS P Agt S) (s0 : S) (phi : ATLForm P Agt) :
    ((C, s0) ⊨ phi) ↔ AcceptsCGS C (atlToACG phi) := by
  constructor
  · intro h_sat
    exact atl_completeness C s0 phi h_sat
  · intro h_accept
    exact atl_soundness C s0 phi h_accept
