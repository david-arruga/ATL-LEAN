import Automata

open Classical

-- =====================================================================
-- 1. SINTAXIS DE LTL
-- =====================================================================

/-- Fórmulas puramente lineales para el contexto del Teorema de LTL a ABW -/
inductive LTLForm (P : Type)
  | prop  : P → LTLForm P
  | neg   : LTLForm P → LTLForm P
  | and   : LTLForm P → LTLForm P → LTLForm P
  | or    : LTLForm P → LTLForm P → LTLForm P
  | next  : LTLForm P → LTLForm P
  | until : LTLForm P → LTLForm P → LTLForm P

-- =====================================================================
-- 2. TRADUCCIÓN DE LTL A ABW (Transición δ)
-- =====================================================================

/--
  Función de transición δ para el autómata ABW generado desde LTL.
  Lean verifica automáticamente que esta función termina porque las llamadas
  recursivas (ltl_delta) siempre se aplican a subfórmulas estrictamente menores.
-/
noncomputable def ltl_delta {P : Type} : LTLForm P → (P → Prop) → PosBool (LTLForm P)
  | LTLForm.prop p, sigma =>
      if sigma p then PosBool.top else PosBool.bot

  | LTLForm.neg f, sigma =>
      dualPosBool (ltl_delta f sigma)

  | LTLForm.and f g, sigma =>
      PosBool.and (ltl_delta f sigma) (ltl_delta g sigma)

  | LTLForm.or f g, sigma =>
      PosBool.or (ltl_delta f sigma) (ltl_delta g sigma)

  | LTLForm.next f, _sigma =>
      PosBool.var f

  | LTLForm.until f g, sigma =>
      -- δ(f U g, σ) = δ(g, σ) ∨ (δ(f, σ) ∧ (f U g))
      PosBool.or (ltl_delta g sigma)
                 (PosBool.and (ltl_delta f sigma) (PosBool.var (LTLForm.until f g)))

-- =====================================================================
-- 3. CONJUNTO DE ACEPTACIÓN DE BÜCHI (B)
-- =====================================================================

/-- El conjunto B contiene únicamente las fórmulas de la forma ¬(ψ1 U ψ2) -/
def ltl_buchi_set {P : Type} : LTLForm P → Prop
  | LTLForm.neg (LTLForm.until _ _) => True
  | _ => False

-- =====================================================================
-- 4. CONSTRUCCIÓN DEL TEOREMA LTL -> ABW
-- =====================================================================

/--
  Construcción exacta del Teorema de Muller-Schupp/Vardi:
  Dado un φ en LTL, se construye un ABW cuyo alfabeto es (P → Prop) y
  sus estados son las subfórmulas (LTLForm P).
-/
noncomputable def ltlToABW {P : Type} (phi : LTLForm P) : ABW (P → Prop) (LTLForm P) where
  q0 := phi
  delta := ltl_delta
  F := ltl_buchi_set

#check ltlToABW
