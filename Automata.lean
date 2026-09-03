import ATL

open Classical

-- =====================================================================
-- 1. FÓRMULAS BOOLEANAS POSITIVAS (B⁺(X)) Y DUALIDAD (Definiciones 3 y 4)
-- =====================================================================

/-- Sintaxis de las fórmulas Booleanas positivas sobre un conjunto de variables X -/
inductive PosBool (X : Type)
  | top  : PosBool X
  | bot  : PosBool X
  | var  : X → PosBool X
  | and  : PosBool X → PosBool X → PosBool X
  | or   : PosBool X → PosBool X → PosBool X

/-- Semántica de satisfacción: Y ⊨ θ evalúa como verdadero si el elemento pertenece al predicado Y -/
def evalPosBool {X : Type} (Y : X → Prop) : PosBool X → Prop
  | PosBool.top     => True
  | PosBool.bot     => False
  | PosBool.var x   => Y x
  | PosBool.and f g => evalPosBool Y f ∧ evalPosBool Y g
  | PosBool.or f g  => evalPosBool Y f ∨ evalPosBool Y g

/-- Dual de una fórmula Booleana positiva (Definición 4) -/
def dualPosBool {X : Type} : PosBool X → PosBool X
  | PosBool.top     => PosBool.bot
  | PosBool.bot     => PosBool.top
  | PosBool.var x   => PosBool.var x
  | PosBool.and f g => PosBool.or (dualPosBool f) (dualPosBool g)
  | PosBool.or f g  => PosBool.and (dualPosBool f) (dualPosBool g)

-- =====================================================================
-- 2. AUTÓMATAS ALTERNANTES SOBRE PALABRAS (ABW) (Sección 2.1)
-- =====================================================================

/-- Una palabra infinita es una secuencia w : Nat → Alphabet -/
def Word (Alphabet : Type) := Nat → Alphabet

/-- Autómata Alternante Büchi sobre Palabras: (Q, Alphabet, q0, δ, F) -/
structure ABW (Alphabet Q : Type) where
  q0 : Q
  delta : Q → Alphabet → PosBool Q
  F : Q → Prop

/-- Inf(π): Predicado de estados que aparecen infinitas veces en una secuencia π -/
def Inf {Q : Type} (pi : Nat → Q) : Q → Prop :=
  fun q => ∀ (n : Nat), ∃ (m : Nat), m ≥ n ∧ pi m = q

/-- Condición de Aceptación Büchi: Inf(π) ∩ F ≠ ∅ -/
def buchiCondition {Q : Type} (F : Q → Prop) (pi : Nat → Q) : Prop :=
  ∃ q, Inf pi q ∧ F q

/-- Condición de Aceptación Co-Büchi: Inf(π) ∩ (Q \ C) = ∅ -/
def cobuchiCondition {Q : Type} (C : Q → Prop) (pi : Nat → Q) : Prop :=
  ∀ q, Inf pi q → C q

/-- Árbol de ejecución (Run Tree) de un ABW -/
def ABWRun (Q : Type) := List Nat → Q

/-- Validación semántica del árbol de ejecución -/
def validABWRun {Alphabet Q : Type} (A : ABW Alphabet Q) (w : Word Alphabet) (r : ABWRun Q) : Prop :=
  r [] = A.q0 ∧
  ∀ (node : List Nat),
    let step := node.length
    let current_q := r node
    let current_symbol := w step
    let children_states := fun (q : Q) => ∃ i, r (node ++ [i]) = q
    evalPosBool children_states (A.delta current_q current_symbol)

/-- Lenguaje Aceptado por el ABW: predicado sobre palabras infinitas -/
def ABWLanguage {Alphabet Q : Type} (A : ABW Alphabet Q) (w : Word Alphabet) : Prop :=
  ∃ (r : ABWRun Q), validABWRun A w r ∧
    ∀ (branch : Nat → List Nat), (∀ i, (branch (i + 1)).length = (branch i).length + 1) →
      buchiCondition A.F (fun i => r (branch i))

-- =====================================================================
-- 3. AUTÓMATAS ALTERNANTES SOBRE ÁRBOLES (ABT) (Sección 2.2)
-- =====================================================================

/-- Autómata Alternante Büchi sobre Árboles k-arios: (Alphabet, Q, q0, k, δ, B) -/
structure ABT (Alphabet Q : Type) (k : Nat) where
  q0 : Q
  delta : Q → Alphabet → PosBool (Fin k × Q)
  B : Q → Prop

/-- Nodo en un árbol k-ario -/
def TreeNode (k : Nat) := List (Fin k)

/-- Árbol de entrada etiquetado con alfabetos de Alphabet -/
def InputTree (Alphabet : Type) (k : Nat) := TreeNode k → Alphabet

/-- Árbol de ejecución de un ABT -/
def ABTRun (Q : Type) (k : Nat) := List Nat → (TreeNode k × Q)

-- =====================================================================
-- 4. PROBLEMAS FUNDAMENTALES DE LA TESIS
-- =====================================================================

/-- Problema de Satisfactibilidad: existe al menos una palabra en el lenguaje -/
def Satisfiable {Alphabet Q : Type} (A_phi : ABW Alphabet Q) : Prop :=
  ∃ (w : Word Alphabet), ABWLanguage A_phi w

/-- Problema de Model-Checking sobre la CGS -/
def ModelChecks {P Agt S Q : Type} (C : CGS P Agt S) (s0 : S) (A_phi : ABW (P → Prop) Q) : Prop :=
  ∀ (lambda : Path S), lambda 0 = s0 → ABWLanguage A_phi (fun i p => C.labeling (lambda i) p)

#check PosBool
#check ABWLanguage
#check Satisfiable
#check ModelChecks
