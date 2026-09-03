import Automata

open Classical

-- =====================================================================
-- 1. ARENA Y SUB-ARENA (Definiciones 3.1 y 3.2 de la Tesis)
-- =====================================================================

/--
  Arena de un juego de 2 jugadores: J = (V, V_acc, V_rej, E)
  V_acc y V_rej forman una partición disjunta de los vértices del juego V.
-/
structure Arena (V : Type) where
  V_acc : V → Prop
  V_rej : V → Prop
  partition : ∀ v, V_acc v ↔ ¬ V_rej v
  E : V → V → Prop
  total : ∀ v, ∃ v', E v v'

/-- Sub-arena inducida por un subconjunto de vértices V' -/
def SubArena {V : Type} (A : Arena V) (V' : V → Prop) : Prop :=
  ∀ v, V' v → ∃ v', V' v' ∧ A.E v v'

-- =====================================================================
-- 2. PLAYS Y ESTRATEGIAS DE JUEGO (Definiciones 3.3 a 3.5)
-- =====================================================================

/-- Un Play (partida) es una secuencia infinita de vértices en la arena ρ ∈ V^ω -/
def GamePlay (V : Type) := Nat → V

/-- Un play es válido si respeta la relación de transición E de la arena -/
def validPlay {V : Type} (A : Arena V) (rho : GamePlay V) : Prop :=
  ∀ n, A.E (rho n) (rho (n + 1))

/-- Estrategia general basada en el historial completo: σ : V* V_i → V -/
def HistoryStrategy (V : Type) := List V → V → V

/-- Estrategia sin memoria (Memoryless Strategy): σ : V_i → V -/
def MemorylessStrategy (V : Type) := V → V

/-- Una estrategia sin memoria es válida si sus decisiones siguen aristas válidas -/
def validMemorylessStrategy {V : Type} (A : Arena V) (V_player : V → Prop) (sigma : MemorylessStrategy V) : Prop :=
  ∀ v, V_player v → A.E v (sigma v)

/-- Un play es consistente con la estrategia del jugador Accept -/
def playConsistentAcc {V : Type} (A : Arena V) (sigma : MemorylessStrategy V) (rho : GamePlay V) : Prop :=
  validPlay A rho ∧ ∀ n, A.V_acc (rho n) → rho (n + 1) = sigma (rho n)

-- =====================================================================
-- 3. JUEGOS DE BÜCHI Y REGIONES GANADORAS (Definiciones 3.6 a 3.8)
-- =====================================================================

/-- Estructura de un Juego: Arena + Condición de Victoria (Win ⊆ V^ω) -/
structure Game (V : Type) where
  arena : Arena V
  win : GamePlay V → Prop

/-- Juego de Büchi con conjunto de recurrencia F -/
def buchiGame {V : Type} (A : Arena V) (F : V → Prop) : Game V where
  arena := A
  win := fun rho => buchiCondition F rho

/-- Estrategia ganadora para Accept desde un vértice inicial v0 -/
def WinningStrategyAcc {V : Type} (G : Game V) (sigma : MemorylessStrategy V) (v0 : V) : Prop :=
  validMemorylessStrategy G.arena G.arena.V_acc sigma ∧
  ∀ (rho : GamePlay V), rho 0 = v0 ∧ playConsistentAcc G.arena sigma rho → G.win rho

/-- Región ganadora W_acc(G) para el jugador Accept -/
def WinningRegionAcc {V : Type} (G : Game V) : V → Prop :=
  fun v => ∃ (sigma : MemorylessStrategy V), WinningStrategyAcc G sigma v

-- =====================================================================
-- 4. DETERMINACIÓN SIN MEMORIA DE BÜCHI (Proposición 3.1)
-- =====================================================================

/--
  Teorema de Emerson & Jutla (1991):
  Los juegos de Büchi están determinados sin memoria. Desde cualquier vértice,
  o bien Accept tiene una estrategia ganadora sin memoria, o bien Reject la tiene.
-/
axiom emerson_jutla_memoryless_determinacy {V : Type} (A : Arena V) (F : V → Prop) (v : V) :
  (WinningRegionAcc (buchiGame A F) v) ∨
  (∃ (tau : MemorylessStrategy V), validMemorylessStrategy A A.V_rej tau ∧
    ∀ (rho : GamePlay V), rho 0 = v → ¬ buchiCondition F rho)

#check Arena
#check GamePlay
#check buchiGame
#check WinningRegionAcc
#check emerson_jutla_memoryless_determinacy
