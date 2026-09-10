import ACG

/-! Foundations for the revised ATL compiler. This module deliberately does not
import Centraltheorem2: its legacy axioms cannot justify the new results. -/
namespace ATLCompilation

/-- true means an outer negation; strategic operands remain normalized positively. -/
inductive Form (P Agt : Type)
  | truth : Bool → Form P Agt
  | lit : Bool → P → Form P Agt
  | conj : Form P Agt → Form P Agt → Form P Agt
  | disj : Form P Agt → Form P Agt → Form P Agt
  | next : Bool → (Agt → Prop) → Form P Agt → Form P Agt
  | globally : Bool → (Agt → Prop) → Form P Agt → Form P Agt
  | until : Bool → (Agt → Prop) → Form P Agt → Form P Agt → Form P Agt

def signedTruth (negative : Bool) (p : Prop) : Prop :=
  if negative then ¬ p else p

def Holds {P Agt S : Type} (C : CGS P Agt S) (s : S) : Form P Agt → Prop
  | .truth b => b = true
  | .lit b p => signedTruth b (C.labeling s p)
  | .conj f g => Holds C s f ∧ Holds C s g
  | .disj f g => Holds C s f ∨ Holds C s g
  | .next b A f => signedTruth b
      (∃ mu : CoalitionMove C A s, ∀ t, moveOutcome C A s mu t → Holds C t f)
  | .globally b A f => signedTruth b
      (∃ F : Strategy C A, ∀ path, out_paths C A s F path → ∀ i, Holds C (path i) f)
  | .until b A f g => signedTruth b
      (∃ F : Strategy C A, ∀ path, out_paths C A s F path →
        ∃ i, Holds C (path i) g ∧ ∀ j, j < i → Holds C (path j) f)

/-- Polarity recursion eliminates Boolean negations, never exchanges coalitions. -/
def normalize {P Agt : Type} : ATLForm P Agt → Bool → Form P Agt
  | .top, b => .truth (!b)
  | .bot, b => .truth b
  | .prop p, b => .lit b p
  | .neg f, b => normalize f (!b)
  | .or f g, b => if b then .conj (normalize f true) (normalize g true)
      else .disj (normalize f false) (normalize g false)
  | .ax A f, b => .next b A (normalize f false)
  | .ag A f, b => .globally b A (normalize f false)
  | .au A f g, b => .until b A (normalize f false) (normalize g false)

theorem normalize_correct {P Agt S : Type} (C : CGS P Agt S)
    (f : ATLForm P Agt) (b : Bool) (s : S) :
    Holds C s (normalize f b) ↔ signedTruth b (models C s f) := by
  classical
  induction f generalizing b s with
  | top => cases b <;> simp [normalize, Holds, signedTruth, models]
  | bot => cases b <;> simp [normalize, Holds, signedTruth, models]
  | prop p => cases b <;> simp [normalize, Holds, signedTruth, models]
  | neg f ih => cases b <;> simp [normalize, models, ih, signedTruth]
  | or f g ihf ihg => cases b <;> simp [normalize, Holds, ihf, ihg, models, signedTruth]
  | ax A f ih => cases b <;> simp [normalize, Holds, ih, models, signedTruth]
  | ag A f ih => cases b <;> simp [normalize, Holds, ih, models, signedTruth]
  | au A f g ihf ihg => cases b <;> simp [normalize, Holds, ihf, ihg, models, signedTruth]

def negate {P Agt : Type} : Form P Agt → Form P Agt
  | .truth b => .truth (!b)
  | .lit b p => .lit (!b) p
  | .conj f g => .disj (negate f) (negate g)
  | .disj f g => .conj (negate f) (negate g)
  | .next b A f => .next (!b) A f
  | .globally b A f => .globally (!b) A f
  | .until b A f g => .until (!b) A f g

theorem negate_involutive {P Agt : Type} (f : Form P Agt) :
    negate (negate f) = f := by
  induction f <;> simp_all [negate]

theorem negate_correct {P Agt S : Type} (C : CGS P Agt S)
    (f : Form P Agt) (s : S) : Holds C s (negate f) ↔ ¬ Holds C s f := by
  classical
  induction f generalizing s with
  | truth b => cases b <;> simp [negate, Holds]
  | lit b p => cases b <;> simp [negate, Holds, signedTruth]
  | conj f g ihf ihg =>
      simp only [negate, Holds, ihf, ihg]
      constructor
      · rintro (hf | hg) ⟨hf', hg'⟩
        · exact hf hf'
        · exact hg hg'
      · intro h
        by_cases hf : Holds C s f
        · exact Or.inr (fun hg => h ⟨hf, hg⟩)
        · exact Or.inl hf
  | disj f g ihf ihg => simp [negate, Holds, ihf, ihg]
  | next b A f ih => cases b <;> simp [negate, Holds, signedTruth]
  | globally b A f ih => cases b <;> simp [negate, Holds, signedTruth]
  | «until» b A f g ihf ihg => cases b <;> simp [negate, Holds, signedTruth]

def inputSize {P Agt : Type} : ATLForm P Agt → Nat
  | .top | .bot | .prop _ => 1
  | .neg f | .ax _ f | .ag _ f => 1 + inputSize f
  | .or f g | .au _ f g => 1 + inputSize f + inputSize g

def nodeCount {P Agt : Type} : Form P Agt → Nat
  | .truth _ | .lit _ _ => 1
  | .next _ _ f | .globally _ _ f => 1 + nodeCount f
  | .conj f g | .disj f g | .until _ _ f g => 1 + nodeCount f + nodeCount g

theorem normalize_size_le {P Agt : Type} (f : ATLForm P Agt) (b : Bool) :
    nodeCount (normalize f b) ≤ inputSize f := by
  induction f generalizing b with
  | top => cases b <;> simp [normalize, nodeCount, inputSize]
  | bot => cases b <;> simp [normalize, nodeCount, inputSize]
  | prop p => cases b <;> simp [normalize, nodeCount, inputSize]
  | neg f ih =>
      simp only [normalize, inputSize]
      have h := ih (!b)
      omega
  | or f g ihf ihg =>
      cases b <;> simp only [normalize, Bool.false_eq_true, ↓reduceIte, nodeCount, inputSize]
      all_goals have hf := ihf true; have hf' := ihf false
      all_goals have hg := ihg true; have hg' := ihg false
      all_goals omega
  | ax A f ih => simpa [normalize, nodeCount, inputSize] using Nat.add_le_add_left (ih false) 1
  | ag A f ih => simpa [normalize, nodeCount, inputSize] using Nat.add_le_add_left (ih false) 1
  | au A f g ihf ihg =>
      simp only [normalize, nodeCount, inputSize]
      have hf := ihf false
      have hg := ihg false
      omega

/-- Explicit finite candidate list, retaining duplicates and historical continuations.
Closure/minimality and transition-target membership are separate proof obligations. -/
def closureCandidates {P Agt : Type} : Form P Agt → List (Form P Agt)
  | f@(.truth _) | f@(.lit _ _) => [f, negate f]
  | f@(.conj g h) | f@(.disj g h) => f :: negate f :: (closureCandidates g ++ closureCandidates h)
  | f@(.next _ _ g) => f :: negate f :: closureCandidates g
  | f@(.globally _ A g) => f :: negate f ::
      .next false A (.globally false A g) :: .next true A (.globally false A g) :: closureCandidates g
  | f@(.until _ A g h) => f :: negate f ::
      .next false A (.until false A g h) :: .next true A (.until false A g h) ::
      (closureCandidates g ++ closureCandidates h)

theorem self_mem_candidates {P Agt : Type} (f : Form P Agt) :
    f ∈ closureCandidates f := by
  cases f <;> simp [closureCandidates]

theorem candidates_length_le {P Agt : Type} (f : Form P Agt) :
    (closureCandidates f).length ≤ 4 * nodeCount f := by
  induction f <;> simp_all only [closureCandidates, List.length_cons,
    List.length_nil, List.length_append, nodeCount] <;> omega

theorem input_candidates_bound {P Agt : Type} (f : ATLForm P Agt) :
    (closureCandidates (normalize f false)).length ≤ 4 * inputSize f :=
  (candidates_length_le _).trans (Nat.mul_le_mul_left 4 (normalize_size_le f false))

/-- Finite occurrence indices; equality of coalitions is not needed for enumeration. -/
abbrev CandidateIndex {P Agt : Type} (f : Form P Agt) := Fin (closureCandidates f).length

def candidateLabel {P Agt : Type} (f : Form P Agt) (i : CandidateIndex f) : Form P Agt :=
  (closureCandidates f)[i.val]

open Classical in
/-- Transition specification on normalized formulas, not yet a compiler on finite indices. -/
noncomputable def deltaSpec {P Agt : Type} :
    Form P Agt → (P → Prop) → PosBool (StrategicAtom (Form P Agt) Agt)
  | .truth true, _ => .top
  | .truth false, _ => .bot
  | .lit b p, sigma => if signedTruth b (sigma p) then .top else .bot
  | .conj f g, _ => .and (.var (.silent f)) (.var (.silent g))
  | .disj f g, _ => .or (.var (.silent f)) (.var (.silent g))
  | .next false A f, _ => .var (.box f A)
  | .next true A f, _ => .var (.diamond (negate f) (complement A))
  | f@(.globally false A g), _ => .and (.var (.silent g)) (.var (.box f A))
  | f@(.globally true A g), _ =>
      .or (.var (.silent (negate g))) (.var (.diamond f (complement A)))
  | f@(.until false A g h), _ =>
      .or (.var (.silent h)) (.and (.var (.silent g)) (.var (.box f A)))
  | f@(.until true A g h), _ => .and (.var (.silent (negate h)))
      (.or (.var (.silent (negate g))) (.var (.diamond f (complement A))))

def buchiSpec {P Agt : Type} : Form P Agt → Prop
  | .globally false _ _ | .until true _ _ _ => True
  | _ => False

/-- A proposed finite compiler output. Existence is not assumed. -/
structure Output (P Agt : Type) where
  stateCount : Nat
  automaton : ACG (P → Prop) Agt (Fin stateCount)

/-- Semantic obligation, quantified over every starting state via run acceptance. -/
def Correct {P Agt : Type} (f : ATLForm P Agt) (out : Output P Agt) : Prop :=
  ∀ (S : Type) (C : CGS P Agt S), C.InThesisScope → ∀ s : S,
    AcceptsCGSByRunFrom C out.automaton out.automaton.q0 s ↔ models C s f

/-- State-count obligation only: this does not assert running time. -/
def LinearStates {P Agt : Type} (compile : ATLForm P Agt → Output P Agt) : Prop :=
  ∃ k : Nat, ∀ f, (compile f).stateCount ≤ k * inputSize f

/-- Concrete regression for the old Boolean dual-without-renaming problem. -/
theorem normalize_neg_or_bot {P Agt : Type} :
    normalize (ATLForm.neg (ATLForm.or (.bot : ATLForm P Agt) .bot)) false =
      .conj (.truth true) (.truth true) := rfl

#print axioms normalize_correct
#print axioms negate_correct
#print axioms negate_involutive
#print axioms normalize_size_le
#print axioms input_candidates_bound

end ATLCompilation
