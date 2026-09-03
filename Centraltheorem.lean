import ACG

open Classical

-- =====================================================================
-- 1. CONJUNTO DE ACEPTACIÓN BÜCHI (B ⊆ Q)
-- =====================================================================

/--
  El conjunto de aceptación B se compone de las fórmulas invariantes:
  - ⟨⟨A⟩⟩ □ ψ
  - ¬⟨⟨A⟩⟩ (ψ1 U ψ2)
-/
def atl_buchi_set {P Agt : Type} : ATLForm P Agt → Prop
  | ATLForm.ag _ _                  => True
  | ATLForm.neg (ATLForm.au _ _ _)  => True
  | _                               => False

-- =====================================================================
-- 2. FUNCIÓN DE TRANSICIÓN δ (Definición inductiva exacta)
-- =====================================================================

/--
  Función de transición δ : Q × Σ → B⁺(Q × ({□, ♢} × 2^A ∪ {ε}))
  Implementa la lista inductiva de los casos del Teorema Principal.
-/
noncomputable def atl_delta {P Agt : Type} :
    ATLForm P Agt → (P → Prop) → PosBool (StrategicAtom (ATLForm P Agt) Agt)
  -- 1. δ(⊤, σ) = ⊤
  | ATLForm.top, _ => PosBool.top

  -- 2. δ(⊥, σ) = ⊥
  | ATLForm.bot, _ => PosBool.bot

  -- 3 & 4. δ(p, σ)
  | ATLForm.prop p, sigma =>
      if sigma p then PosBool.top else PosBool.bot

  -- 5 & 6. δ(¬p, σ)
  | ATLForm.neg (ATLForm.prop p), sigma =>
      if sigma p then PosBool.bot else PosBool.top

  -- 7 & 8. δ(φ1 ∨ φ2, σ) = (φ1, ε) ∨ (φ2, ε)
  -- La conjunción (φ1 ∧ φ2) se procesa automáticamente por dualPosBool sobre (or/neg)
  | ATLForm.or f g, _ =>
      PosBool.or
        (PosBool.var (StrategicAtom.silent f))
        (PosBool.var (StrategicAtom.silent g))

  -- 9. δ(⟨⟨A⟩⟩ ◯ φ, σ) = (φ, □, A)
  | ATLForm.ax A f, _ =>
      PosBool.var (StrategicAtom.box f A)

  -- 10. δ(¬⟨⟨A⟩⟩ ◯ φ, σ) = (~φ, ♢, Ω \ A)
  | ATLForm.neg (ATLForm.ax A f), _ =>
      PosBool.var (StrategicAtom.diamond (sim f) (complement A))

  -- 11. δ(⟨⟨A⟩⟩ □ φ, σ) = (φ, ε) ∧ (⟨⟨A⟩⟩ □ φ, □, A)
  | ATLForm.ag A f, _ =>
      PosBool.and
        (PosBool.var (StrategicAtom.silent f))
        (PosBool.var (StrategicAtom.box (ATLForm.ag A f) A))

  -- 12. δ(¬⟨⟨A⟩⟩ □ φ, σ) = (~φ, ε) ∨ (¬⟨⟨A⟩⟩ □ φ, ♢, Ω \ A)
  | ATLForm.neg (ATLForm.ag A f), _ =>
      PosBool.or
        (PosBool.var (StrategicAtom.silent (sim f)))
        (PosBool.var (StrategicAtom.diamond (ATLForm.neg (ATLForm.ag A f)) (complement A)))

  -- 13. δ(⟨⟨A⟩⟩ φ1 U φ2, σ) = (φ2, ε) ∨ ((φ1, ε) ∧ (⟨⟨A⟩⟩ φ1 U φ2, □, A))
  | ATLForm.au A f g, _ =>
      PosBool.or
        (PosBool.var (StrategicAtom.silent g))
        (PosBool.and
          (PosBool.var (StrategicAtom.silent f))
          (PosBool.var (StrategicAtom.box (ATLForm.au A f g) A)))

  -- 14. δ(¬⟨⟨A⟩⟩ φ1 U φ2, σ) = (~φ2, ε) ∧ ((~φ1, ε) ∨ (¬⟨⟨A⟩⟩ φ1 U φ2, ♢, Ω \ A))
  | ATLForm.neg (ATLForm.au A f g), _ =>
      PosBool.and
        (PosBool.var (StrategicAtom.silent (sim g)))
        (PosBool.or
          (PosBool.var (StrategicAtom.silent (sim f)))
          (PosBool.var (StrategicAtom.diamond (ATLForm.neg (ATLForm.au A f g)) (complement A))))

  -- Regla de apoyo para negaciones generales (aplica dualidad Booleana)
  | ATLForm.neg f, sigma => dualPosBool (atl_delta f sigma)

-- =====================================================================
-- 3. CONSTRUCCIÓN DEL AUTÓMATA A_φ (Definición del Teorema)
-- =====================================================================

/--
  Construcción de A_φ = (Σ, Q, q0, δ, B)
  donde q0 = φ, δ = atl_delta y B = atl_buchi_set.
-/
noncomputable def atlToACG {P Agt : Type} (phi : ATLForm P Agt) :
    ACG (P → Prop) Agt (ATLForm P Agt) where
  q0 := phi
  delta := atl_delta
  B := atl_buchi_set

-- =====================================================================
-- 4. LEMA DE SOUNDNESS (Inducción sobre la fórmula)
-- =====================================================================

/--
  Lemma (Soundness):
  Si el autómata A_φ acepta la CGS C desde el estado s0,
  entonces (C, s0) ⊨ φ.
-/
theorem atl_soundness {P Agt S : Type}
    (C : CGS P Agt S) (s0 : S) (phi : ATLForm P Agt)
    (h_accept : AcceptsCGS C (atlToACG phi)) : (C, s0) ⊨ phi := by
  induction phi generalizing s0 with
  | top =>
      trivial

  | bot =>
      obtain ⟨sigma, h_win⟩ := h_accept
      have h_valid := h_win.1 (ACGGamePos.statePos ATLForm.bot s0) trivial
      cases h_sig : sigma (ACGGamePos.statePos ATLForm.bot s0) with
      | statePos q' s' =>
          rw [h_sig] at h_valid
          dsimp [acgAcceptanceGame, buchiGame, acgArena, acgE] at h_valid
      | atomPos s' a =>
          rw [h_sig] at h_valid
          dsimp [acgAcceptanceGame, buchiGame, acgArena, acgE, atlToACG, atl_delta, evalPosBool] at h_valid
          rcases h_valid with ⟨_, H, h_eval, _⟩
          exact False.elim h_eval

  | prop p =>
      by_cases h_p : C.labeling s0 p
      · exact h_p
      · obtain ⟨sigma, h_win⟩ := h_accept
        have h_valid := h_win.1 (ACGGamePos.statePos (ATLForm.prop p) s0) trivial
        cases h_sig : sigma (ACGGamePos.statePos (ATLForm.prop p) s0) with
        | statePos q' s' =>
            rw [h_sig] at h_valid
            dsimp [acgAcceptanceGame, buchiGame, acgArena, acgE] at h_valid
        | atomPos s' a =>
            rw [h_sig] at h_valid
            dsimp [acgAcceptanceGame, buchiGame, acgArena, acgE, atlToACG, atl_delta] at h_valid
            rw [if_neg h_p] at h_valid
            dsimp [evalPosBool] at h_valid
            rcases h_valid with ⟨_, H, h_eval, _⟩
            exact False.elim h_eval

  | neg f ih =>
      sorry

  | or f g ih_f ih_g =>
      sorry

  | ax A f ih =>
      sorry

  | ag A f ih =>
      sorry

  | au A f g ih_f ih_g =>
      sorry
-- =====================================================================
-- 5. STATEMENT Y ENSAMBLAJE DEL TEOREMA PRINCIPAL (Theorem 4.1)
-- =====================================================================

/--
  Theorem (ATL to ACG):
  Dada una fórmula ATL φ y una CGS C, la estructura C desde el estado s0
  satisface φ si y solo si el autómata ACG A_φ acepta C.
-/
theorem main_theorem_atl_to_acg {P Agt S : Type}
    (C : CGS P Agt S) (s0 : S) (phi : ATLForm P Agt) :
    ((C, s0) ⊨ phi) ↔ AcceptsCGS C (atlToACG phi) := by
  constructor
  · -- Completeness (⊨ implies AcceptsCGS)
    sorry
  · -- Soundness (AcceptsCGS implies ⊨)
    intro h_accept
    exact atl_soundness C s0 phi h_accept

#check atlToACG
#check main_theorem_atl_to_acg
