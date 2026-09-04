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
-- 4. LEMA DE SOUNDNESS (Inducción sobre la fórmula)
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
      obtain ⟨sigma, h_win⟩ := h_accept
      have h_valid := h_win.1 (ACGGamePos.statePos (ATLForm.neg f) s0) trivial
      obtain ⟨H, _, h_eval⟩ := acgE_state_inv h_valid
      sorry

  | or f g ih_f ih_g =>
      obtain ⟨sigma, h_win⟩ := h_accept
      have h_valid := h_win.1 (ACGGamePos.statePos (ATLForm.or f g) s0) trivial
      obtain ⟨H, _, h_eval⟩ := acgE_state_inv h_valid
      dsimp [atlToACG, atl_delta, evalPosBool] at h_eval
      rcases h_eval with h_eval_f | h_eval_g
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
      have h_atom : H (StrategicAtom.box f A) := h_eval

      have h_valid_box := h_win.1 (ACGGamePos.atomPos s0 (StrategicAtom.box f A)) trivial
      obtain ⟨muA, _⟩ := acgE_box_inv h_valid_box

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

      have h_valid_box := h_win.1 (ACGGamePos.atomPos s0 (StrategicAtom.box (ATLForm.ag A f) A)) trivial
      obtain ⟨muA, _⟩ := acgE_box_inv h_valid_box

      sorry

  | au A f g ih_f ih_g =>
      obtain ⟨sigma, h_win⟩ := h_accept
      have h_valid_state := h_win.1 (ACGGamePos.statePos (ATLForm.au A f g) s0) trivial
      obtain ⟨H, _, h_eval⟩ := acgE_state_inv h_valid_state
      dsimp [atlToACG, atl_delta, evalPosBool] at h_eval
      rcases h_eval with h_g | ⟨h_f, h_box_au⟩
      · sorry
      · have h_valid_box := h_win.1 (ACGGamePos.atomPos s0 (StrategicAtom.box (ATLForm.au A f g) A)) trivial
        obtain ⟨muA, _⟩ := acgE_box_inv h_valid_box
        sorry

-- =====================================================================
-- 5. LEMA DE COMPLETENESS (Inducción sobre la fórmula)
-- =====================================================================

theorem atl_completeness {P Agt S : Type}
    (C : CGS P Agt S) (s0 : S) (phi : ATLForm P Agt)
    (h_sat : (C, s0) ⊨ phi) : AcceptsCGS C (atlToACG phi) := by
  induction phi generalizing s0 with
  | top =>
      -- (C, s0) ⊨ top. delta(top, l(s0)) = PosBool.top.
      sorry

  | bot =>
      -- Caso 100% demostrado: la hipótesis semántica h_sat es la falsedad directa.
      exfalso
      exact h_sat

  | prop p =>
      have h_lbl : C.labeling s0 p := h_sat
      have h_delta : atl_delta (ATLForm.prop (Agt := Agt) p) (C.labeling s0) =
          (PosBool.top : PosBool (StrategicAtom (ATLForm P Agt) Agt)) := by
        dsimp [atl_delta]
        rw [if_pos h_lbl]
      sorry

  | neg f ih =>
      -- h_sat : (C, s0) ⊨ neg f
      sorry

  | or f g ih_f ih_g =>
      rcases h_sat with h_f | h_g
      · obtain ⟨sigma_f, h_win_f⟩ := ih_f s0 h_f
        sorry
      · obtain ⟨sigma_g, h_win_g⟩ := ih_g s0 h_g
        sorry

  | ax A f ih =>
      obtain ⟨muA, h_succ⟩ := h_sat
      have h_ih_succ : ∀ (s' : S), moveOutcome C A s0 muA s' → AcceptsCGS C (atlToACG f) := by
        intro s' h_trans
        exact ih s' (h_succ s' h_trans)
      sorry

  | ag A f ih =>
      obtain ⟨muA, h_paths⟩ := h_sat
      have h_ih_f : AcceptsCGS C (atlToACG f) := by
        sorry
      sorry

  | au A f g ih_f ih_g =>
      obtain ⟨w, h_win⟩ := h_sat
      sorry

-- =====================================================================
-- 6. STATEMENT Y ENSAMBLAJE DEL TEOREMA PRINCIPAL
-- =====================================================================

theorem main_theorem_atl_to_acg {P Agt S : Type}
    (C : CGS P Agt S) (s0 : S) (phi : ATLForm P Agt) :
    ((C, s0) ⊨ phi) ↔ AcceptsCGS C (atlToACG phi) := by
  constructor
  · intro h_sat
    exact atl_completeness C s0 phi h_sat
  · intro h_accept
    exact atl_soundness C s0 phi h_accept

#check atlToACG
#check main_theorem_atl_to_acg
