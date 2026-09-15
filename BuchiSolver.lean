import Games
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! Finite executable attractors. This is a reference fixed-point algorithm,
not yet the queue implementation or the Büchi elimination solver. -/
namespace BuchiSolver

structure FiniteArena (n : Nat) where
  owner : Fin n → Bool
  succ : Fin n → Finset (Fin n)
  total : ∀ v, (succ v).Nonempty

def FiniteArena.toArena {n : Nat} (G : FiniteArena n) : Arena (Fin n) where
  V_acc v := G.owner v = true
  V_rej v := G.owner v = false
  partition v := by cases h : G.owner v <;> simp [h]
  E v w := w ∈ G.succ v
  total v := G.total v

variable {n : Nat}

/-- All quantifiers use the CURRENT vertex set K. -/
def pre (G : FiniteArena n) (K : Finset (Fin n)) (player : Bool)
    (X : Finset (Fin n)) : Finset (Fin n) :=
  K.filter fun v => if G.owner v = player then
    ((G.succ v ∩ K) ∩ X).Nonempty else (G.succ v ∩ K) ⊆ X

theorem pre_subset (G : FiniteArena n) (K X : Finset (Fin n)) (i : Bool) :
    pre G K i X ⊆ K := Finset.filter_subset _ _

theorem pre_mono (G : FiniteArena n) (K X Y : Finset (Fin n)) (i : Bool)
    (h : X ⊆ Y) : pre G K i X ⊆ pre G K i Y := by
  intro v hv
  simp only [pre, Finset.mem_filter] at hv ⊢
  refine ⟨hv.1, ?_⟩
  by_cases ho : G.owner v = i
  · simp only [if_pos ho] at hv ⊢
    obtain ⟨w, hw⟩ := hv.2
    exact ⟨w, Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp hw).1, h (Finset.mem_inter.mp hw).2⟩⟩
  · simp only [if_neg ho] at hv ⊢
    exact fun w hw => h (hv.2 hw)

def step (G : FiniteArena n) (K : Finset (Fin n)) (i : Bool)
    (X : Finset (Fin n)) : Finset (Fin n) := X ∪ pre G K i X

theorem subset_step (G : FiniteArena n) (K X : Finset (Fin n)) (i : Bool) :
    X ⊆ step G K i X := Finset.subset_union_left

theorem step_subset (G : FiniteArena n) (K X : Finset (Fin n)) (i : Bool)
    (hX : X ⊆ K) : step G K i X ⊆ K :=
  Finset.union_subset hX (pre_subset G K X i)

theorem step_mono (G : FiniteArena n) (K X Y : Finset (Fin n)) (i : Bool)
    (h : X ⊆ Y) : step G K i X ⊆ step G K i Y :=
  Finset.union_subset_union h (pre_mono G K X Y i h)

theorem remaining_decreases (G : FiniteArena n) (K X : Finset (Fin n))
    (i : Bool) (hX : X ⊆ K) (hne : step G K i X ≠ X) :
    K.card - (step G K i X).card < K.card - X.card := by
  have hs : X ⊂ step G K i X :=
    (Finset.ssubset_iff_subset_ne).mpr
      ⟨subset_step G K X i, fun he => hne he.symm⟩
  have hlt := Finset.card_lt_card hs
  have hle := Finset.card_le_card (step_subset G K X i hX)
  omega

/-- The returned finite set carries containment, closure and leastness proofs.
The recursion is justified by the strictly decreasing number of missing vertices.
Proof fields are erased during execution. -/
def close (G : FiniteArena n) (K : Finset (Fin n)) (i : Bool)
    (X : Finset (Fin n)) (hX : X ⊆ K) :
    {Y : Finset (Fin n) // X ⊆ Y ∧ Y ⊆ K ∧ step G K i Y = Y ∧
      ∀ Z : Finset (Fin n), X ⊆ Z → step G K i Z = Z → Y ⊆ Z} :=
  if he : step G K i X = X then
    ⟨X, Finset.Subset.refl _, hX, he, fun _ h _ => h⟩
  else
    let r := close G K i (step G K i X) (step_subset G K X i hX)
    ⟨r.val, (subset_step G K X i).trans r.property.1,
      r.property.2.1, r.property.2.2.1, by
        intro Z hXZ hZ
        apply r.property.2.2.2 Z
        · simpa only [hZ] using step_mono G K X Z i hXZ
        · exact hZ⟩
termination_by K.card - X.card
decreasing_by exact remaining_decreases G K X i hX he

def attractor (G : FiniteArena n) (K : Finset (Fin n)) (i : Bool)
    (U : Finset (Fin n)) : Finset (Fin n) :=
  (close G K i (U ∩ K) Finset.inter_subset_right).val

theorem attractor_correct (G : FiniteArena n) (K U : Finset (Fin n)) (i : Bool)
    (hU : U ⊆ K) :
    U ⊆ attractor G K i U ∧ attractor G K i U ⊆ K ∧
    step G K i (attractor G K i U) = attractor G K i U ∧
    ∀ Z : Finset (Fin n), U ⊆ Z → step G K i Z = Z →
      attractor G K i U ⊆ Z := by
  have h := (close G K i (U ∩ K) Finset.inter_subset_right).property
  have hu : U ∩ K = U := Finset.inter_eq_left.mpr hU
  simpa only [attractor, hu] using h

/-- Closure here is exactly closure under the thesis predecessor operator. -/
theorem step_eq_iff (G : FiniteArena n) (K X : Finset (Fin n)) (i : Bool) :
    step G K i X = X ↔ pre G K i X ⊆ X := by
  simp only [step, Finset.union_eq_left]

#print axioms attractor_correct
#print axioms remaining_decreases
end BuchiSolver
