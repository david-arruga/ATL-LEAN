open Classical
variable (P Agt S : Type)
/-- Un movimiento válido para el agente 'a' en el estado 's' -/
def Move (num_moves : Agt → S → Nat) (a : Agt) (s : S) :=
  { m : Nat // 1 ≤ m ∧ m ≤ num_moves a s }

#check Move

/-- Decisión conjunta en el estado 's' (asigna un movimiento válido a cada agente) -/
def JointDecision (num_moves : Agt → S → Nat) (s : S) :=
  ∀ (a : Agt), Move Agt S num_moves a s

#check JointDecision

/-- Estructura de Juego Concurrente (CGS) -/
structure CGS (P Agt S : Type) where
  s0 : S
  labeling : S → P → Prop
  num_moves : Agt → S → Nat
  num_moves_pos : ∀ (a : Agt) (s : S), num_moves a s ≥ 1
  tau : (s : S) → JointDecision Agt S num_moves s → S

#check CGS

variable {P Agt S : Type} (C : CGS P Agt S)

/-- Estado sucesor: s' es sucesor de s si existe una decisión conjunta d tal que tau(s, d) = s' -/
def IsSuccessor (s s' : S) : Prop :=
  ∃ (d : JointDecision Agt S C.num_moves s), C.tau s d = s'

#check IsSuccessor

/-- Movimiento de una coalición A (Agt → Prop) en el estado s -/
def CoalitionMove (A : Agt → Prop) (s : S) :=
  ∀ (a : Agt), A a → Move Agt S C.num_moves a s

#check CoalitionMove

/-- Restricción de una decisión conjunta a la coalición A -/
def restrictJoint (s : S) (d : JointDecision Agt S C.num_moves s) (A : Agt → Prop) : CoalitionMove C A s :=
  fun a _ => d a

#check restrictJoint

/-- Combinación (disjoint union ⊎) de un movimiento de A y uno del complemento (¬A) -/
noncomputable def combineMoves (A : Agt → Prop) (s : S)
    (muA : CoalitionMove C A s)
    (muAc : CoalitionMove C (fun a => ¬ A a) s) : JointDecision Agt S C.num_moves s :=
  fun a => @dite _ (A a) (Classical.propDecidable (A a))
    (fun h => muA a h)
    (fun h => muAc a h)

#check combineMoves

/-- Conjunto de resultados de un A-move: definimos los estados s' que pertenecen a out(s, muA) -/
def moveOutcome (A : Agt → Prop) (s : S) (muA : CoalitionMove C A s) (s' : S) : Prop :=
  ∃ (d : JointDecision Agt S C.num_moves s), restrictJoint C s d A = muA ∧ C.tau s d = s'

#check moveOutcome

/-- Estrategia para la coalición A: asigna un movimiento válido al último estado de la historia -/
def Strategy (A : Agt → Prop) :=
  (h : List S) → (h_nonempty : h ≠ []) → CoalitionMove C A (h.getLast h_nonempty)

#check Strategy

/-- Contramovimiento en el estado s: función que responde a cada A-move con un estado sucesor válido -/
def CounterMove (A : Agt → Prop) (s : S) :=
  { f : CoalitionMove C A s → S // ∀ (muA : CoalitionMove C A s), moveOutcome C A s muA (f muA) }

#check CounterMove

/-- Contraestrategia: asigna un contramovimiento al último estado de la historia -/
def CounterStrategy (A : Agt → Prop) :=
  (h : List S) → (h_nonempty : h ≠ []) → CounterMove C A (h.getLast h_nonempty)

#check CounterStrategy

/-- Conjunto de resultados de un contramovimiento (la imagen de la función) -/
def counterMoveOutcome (A : Agt → Prop) (s : S) (muc : CounterMove C A s) (s' : S) : Prop :=
  ∃ (muA : CoalitionMove C A s), muc.val muA = s'

#check counterMoveOutcome

/-- Proposición de Dualidad (Goranko & Van Drimmelen) -/
theorem goranko_van_drimmelen (A : Agt → Prop) (s : S) (Z : S → Prop) :
  (∃ (muA : CoalitionMove C A s), ∀ (s' : S), moveOutcome C A s muA s' → Z s') ↔
  ¬(∃ (muc : CounterMove C A s), ∀ (s' : S), counterMoveOutcome C A s muc s' → ¬ Z s') := by
  sorry

#check goranko_van_drimmelen

-- 1. Definición de los dominios (Proposiciones, Agentes y Estados)
inductive PlantProp
  | safe | start_p | operational | efficient_p | underpowered_p | danger_p | emergency

inductive PlantAgt
  | Reactor | Valve

inductive PlantState
  | start | efficient | underpowered | danger | shutdown

open PlantProp PlantAgt PlantState

-- 2. Función de etiquetado (Tabla SABROSA2)
def plantLabeling : PlantState → PlantProp → Prop
  | start, safe => True
  | start, start_p => True
  | efficient, safe => True
  | efficient, operational => True
  | efficient, efficient_p => True
  | underpowered, safe => True
  | underpowered, operational => True
  | underpowered, underpowered_p => True
  | danger, operational => True
  | danger, danger_p => True
  | shutdown, emergency => True
  | _, _ => False

-- Cada agente tiene exactamente 2 movimientos disponibles en cualquier estado
def plantMoves (_ : PlantAgt) (_ : PlantState) : Nat := 2

-- Prueba matemática de que 2 ≥ 1 (Directo desde el núcleo, sin tácticas)
theorem plantMoves_pos (a : PlantAgt) (s : PlantState) : plantMoves a s ≥ 1 :=
  Nat.le.step Nat.le.refl

-- 3. Función de transición (Tabla SABROSA)
def plantTau (s : PlantState) (d : JointDecision PlantAgt PlantState plantMoves s) : PlantState :=
  let r_move := (d Reactor).val
  let v_move := (d Valve).val
  match s, r_move, v_move with
  | start, 1, 2 => efficient
  | start, _, _ => start
  | efficient, 1, 1 => efficient
  | efficient, 1, 2 => danger
  | efficient, 2, _ => underpowered
  | underpowered, 1, 1 => underpowered
  | underpowered, 1, 2 => efficient
  | underpowered, 2, _ => start
  | danger, 1, 2 => shutdown
  | danger, 1, 1 => danger
  | danger, 2, 2 => efficient
  | danger, 2, 1 => underpowered
  | shutdown, _, _ => start
  | _, _, _ => start -- Comodín obligatorio para los Nat inalcanzables (0, 3, 4...)

#check plantTau

-- 4. Instanciación del CGS de la Central Nuclear
def PowerPlantCGS : CGS PlantProp PlantAgt PlantState where
  s0 := start
  labeling := plantLabeling
  num_moves := plantMoves
  num_moves_pos := plantMoves_pos
  tau := plantTau

-- 5. TEST DE COMPRENSIÓN FINAL
theorem heat_lock_triggers_efficient : IsSuccessor PowerPlantCGS start efficient := by
  -- Usamos 'let' en lugar de 'have' para que Lean pueda computar con estos valores
  let d : JointDecision PlantAgt PlantState plantMoves start := fun a =>
    match a with
    | Reactor => ⟨1, And.intro Nat.le.refl (Nat.le.step Nat.le.refl)⟩
    | Valve   => ⟨2, And.intro (Nat.le.step Nat.le.refl) Nat.le.refl⟩

  -- Ahora Lean sí puede entrar en 'd', ver el 1 y el 2, y evaluar la tabla
  exact ⟨d, rfl⟩

/--
  Simulador interactivo de la Central Nuclear.
  Toma un estado, el movimiento del Reactor (1 o 2) y el de la Valve (1 o 2).
  'by decide' le dice a Lean que calcule automáticamente las pruebas matemáticas
  para que tú no tengas que escribirlas nunca más.
-/
def simularPaso (s : PlantState) (r v : Nat)
    (hr : 1 ≤ r ∧ r ≤ 2 := by decide)
    (hv : 1 ≤ v ∧ v ≤ 2 := by decide) : PlantState :=
  PowerPlantCGS.tau s (fun a => match a with
    | Reactor => ⟨r, hr⟩
    | Valve   => ⟨v, hv⟩)

-- =====================================================================
-- 🎮 ZONA DE PRUEBAS: JUEGA CON LA CENTRAL EN TIEMPO REAL
-- =====================================================================

-- Prueba 1: (start) + (heat=1, lock=2) -> Debería salir 'efficient'
#reduce simularPaso start 1 2

-- Prueba 2: (efficient) + (heat=1, lock=2) -> Debería salir 'danger'
#reduce simularPaso efficient 1 2

-- Prueba 3: (danger) + (cool=2, open=1) -> Debería salir 'underpowered'
#reduce simularPaso danger 2 1

-- Prueba 4: (shutdown) + (lo que sea=2, lo que sea=1) -> Debería salir 'start'
#reduce simularPaso shutdown 2 1
