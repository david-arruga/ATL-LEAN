import ACGFiniteMoves

/-!
Finite executable vertices and local successor enumeration for the compiled
ACG × finite CGS acceptance arena.

The semantic game contains arbitrary Prop-valued model vertices. Those cannot
be enumerated. Executable model vertices therefore store one of the exact
minimal finite supports produced by `programSupports`. This module proves local
soundness of every executable edge under decoding into the existing `acgE`.
It deliberately does NOT yet claim global winning-region equivalence between
the restricted finite arena and the full semantic arena.
-/
namespace ACGFiniteArena

open ATLExecutable ACGExecutableTransition ACGFiniteMoves

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable (p : Program P (CoalitionCode Agt))

abbrev Q := ProgramState p
abbrev ExecAtom := Atom (CoalitionCode Agt) (Q p)

/-- Explicit constructive enumeration of executable strategic atoms. -/
instance execAtomFintype [Fintype Agt] [DecidableEq Agt] : Fintype (ExecAtom p) where
  elems :=
    (Finset.univ.image Atom.silent) ∪
      (Finset.univ.product Finset.univ).image (fun x => Atom.box x.1 x.2) ∪
      (Finset.univ.product Finset.univ).image (fun x => Atom.diamond x.1 x.2)
  complete := by
    intro a
    cases a <;> simp

/-- A finite box-choice payload. -/
abbrev BoxChoiceCode :=
  Σ s : S, Q p × (Σ A : CoalitionCode Agt, CoalitionMoveCode C A s)

/-- A finite diamond-choice payload. The stored move belongs to the flipped
Boolean coalition, which decodes to the semantic complement. -/
abbrev DiaChoiceCode :=
  Σ s : S, Q p × (Σ A : CoalitionCode Agt, CoalitionMoveCode C (flipCoal A) s)

/-- Constructive equality for dependent box-choice payloads. -/
instance boxChoiceCodeDecidableEq [Fintype Agt] [DecidableEq Agt] [DecidableEq S] :
    DecidableEq (BoxChoiceCode C p) := by
  intro x y
  rcases x with ⟨s, q, A, mu⟩
  rcases y with ⟨t, r, B, nu⟩
  by_cases hs : s = t
  · subst t
    by_cases hq : q = r
    · subst r
      by_cases hA : A = B
      · subst B
        by_cases hm : mu = nu
        · subst nu
          exact isTrue rfl
        · exact isFalse (by intro h; cases h; exact hm rfl)
      · exact isFalse (by intro h; cases h; exact hA rfl)
    · exact isFalse (by intro h; cases h; exact hq rfl)
  · exact isFalse (by intro h; cases h; exact hs rfl)

/-- Constructive equality for dependent diamond-choice payloads. -/
instance diaChoiceCodeDecidableEq [Fintype Agt] [DecidableEq Agt] [DecidableEq S] :
    DecidableEq (DiaChoiceCode C p) := by
  intro x y
  rcases x with ⟨s, q, A, mu⟩
  rcases y with ⟨t, r, B, nu⟩
  by_cases hs : s = t
  · subst t
    by_cases hq : q = r
    · subst r
      by_cases hA : A = B
      · subst B
        by_cases hm : mu = nu
        · subst nu
          exact isTrue rfl
        · exact isFalse (by intro h; cases h; exact hm rfl)
      · exact isFalse (by intro h; cases h; exact hA rfl)
    · exact isFalse (by intro h; cases h; exact hq rfl)
  · exact isFalse (by intro h; cases h; exact hs rfl)

/-- Finite executable arena vertices. `support` is the executable replacement
for the semantic game's arbitrary Prop-valued `modelPos`. -/
inductive Vertex (C : CGS P Agt S) (p : Program P (CoalitionCode Agt))
  | state : Q p × S → Vertex C p
  | support : S × Finset (ExecAtom p) → Vertex C p
  | atom : S × ExecAtom p → Vertex C p
  | boxChoice : BoxChoiceCode C p → Vertex C p
  | diaChoice : DiaChoiceCode C p → Vertex C p
  | top
  | bot

/-- Constructive vertex equality under exactly the finite input assumptions used
by the executable arena. -/
instance vertexDecidableEq [Fintype Agt] [DecidableEq Agt] [DecidableEq S] :
    DecidableEq (Vertex C p) := by
  intro x y
  cases x <;> cases y <;>
    first
    | exact isFalse (by intro h; cases h)
    | (rename_i a b; by_cases h : a = b
       · subst b; exact isTrue rfl
       · exact isFalse (by intro hv; cases hv; exact h rfl))
    | exact isTrue rfl

/-- All finite supports over the executable atom type. -/
def supportCodes [Fintype Agt] [DecidableEq Agt] : Finset (Finset (ExecAtom p)) :=
  (Finset.univ : Finset (ExecAtom p)).powerset

@[simp] theorem mem_supportCodes [Fintype Agt] [DecidableEq Agt]
    (H : Finset (ExecAtom p)) : H ∈ supportCodes p := by
  simp [supportCodes]

/-- Enumerate all dependent box-choice payloads without a classical `Fintype`
instance for sigma types. -/
def boxChoiceCodes [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S] :
    Finset (BoxChoiceCode C p) :=
  Finset.univ.biUnion fun s =>
    Finset.univ.biUnion fun q =>
      Finset.univ.biUnion fun A =>
        (coalitionMoves C A s).image fun mu => ⟨s, q, ⟨A, mu⟩⟩

@[simp] theorem mem_boxChoiceCodes [Fintype Agt] [DecidableEq Agt]
    [Fintype S] [DecidableEq S] (x : BoxChoiceCode C p) :
    x ∈ boxChoiceCodes C p := by
  rcases x with ⟨s, q, A, mu⟩
  simp [boxChoiceCodes, mem_coalitionMoves]

/-- Enumerate all dependent diamond-choice payloads. -/
def diaChoiceCodes [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S] :
    Finset (DiaChoiceCode C p) :=
  Finset.univ.biUnion fun s =>
    Finset.univ.biUnion fun q =>
      Finset.univ.biUnion fun A =>
        (coalitionMoves C (flipCoal A) s).image fun nu => ⟨s, q, ⟨A, nu⟩⟩

@[simp] theorem mem_diaChoiceCodes [Fintype Agt] [DecidableEq Agt]
    [Fintype S] [DecidableEq S] (x : DiaChoiceCode C p) :
    x ∈ diaChoiceCodes C p := by
  rcases x with ⟨s, q, A, nu⟩
  simp [diaChoiceCodes, mem_coalitionMoves]

/-- Constructive enumeration of all executable vertices. No `Fintype.ofFinite`
is used: every constructor payload is enumerated directly. -/
instance vertexFintype [Fintype Agt] [DecidableEq Agt]
    [Fintype S] [DecidableEq S] : Fintype (Vertex C p) where
  elems :=
    ((Finset.univ.product Finset.univ).image Vertex.state) ∪
      ((Finset.univ.product (supportCodes p)).image Vertex.support) ∪
      ((Finset.univ.product Finset.univ).image Vertex.atom) ∪
      (boxChoiceCodes C p).image Vertex.boxChoice ∪
      (diaChoiceCodes C p).image Vertex.diaChoice ∪ {Vertex.top, Vertex.bot}
  complete := by
    intro v
    cases v with
    | state qs => rcases qs with ⟨q, s⟩; simp
    | support sh => rcases sh with ⟨s, H⟩; simp
    | atom sa => rcases sa with ⟨s, a⟩; simp
    | boxChoice x => simp
    | diaChoice x => simp
    | top => simp
    | bot => simp

/-- Semantic predicate represented by one finite support. -/
def supportPred (H : Finset (ExecAtom p)) : StrategicAtom (Q p) Agt → Prop :=
  fun a => ∃ x ∈ H, Atom.decode decodeCoal x = a

/-- Decode every executable vertex into the EXISTING semantic acceptance game. -/
def decodeVertex : Vertex C p → ACGGamePos C (Q p)
  | .state qs => .statePos qs.1 qs.2
  | .support sh => .modelPos sh.1 (supportPred p sh.2)
  | .atom sa => .atomPos sa.1 (Atom.decode decodeCoal sa.2)
  | .boxChoice v =>
      .boxChoice v.1 v.2.1 (decodeCoal v.2.2.1)
        (decodeCoalition C v.2.2.1 v.1 v.2.2.2)
  | .diaChoice v =>
      .diaChoice v.1 v.2.1 (decodeCoal v.2.2.1)
        (decodeComplement C v.2.2.1 v.1 v.2.2.2)
  | .top => .topPos
  | .bot => .botPos

/-- Ownership bit for the accepting player, mirroring `acgArena.V_acc`. -/
def ownerAcc : Vertex C p → Bool
  | .state _ => true
  | .support _ => false
  | .atom (_, .silent _) => false
  | .atom (_, .box _ _) => true
  | .atom (_, .diamond _ _) => false
  | .boxChoice _ => false
  | .diaChoice _ => true
  | .top => true
  | .bot => false

/-- Büchi bit, mirroring `acgBuchiSet` on decoded vertices. -/
def buchiBit : Vertex C p → Bool
  | .state qs => programAccepting p qs.1
  | .top => true
  | _ => false

/-- Enumerate all legal executable successors, including the surrender sinks of
`acgE`. The Boolean letter is supplied explicitly because `CGS.labeling` is the
mathematical Prop-valued interface. -/
def successors [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]
    (letter : S → P → Bool) : Vertex C p → Finset (Vertex C p)
  | .state qs =>
      (programSupports flipCoal p qs.1 (letter qs.2)).image
          (fun H => Vertex.support (qs.2, H)) ∪ {Vertex.bot}
  | .support sh =>
      sh.2.image (fun a => Vertex.atom (sh.1, a)) ∪ {Vertex.top}
  | .atom (s, .silent q) => {Vertex.state (q, s)}
  | .atom (s, .box q A) =>
      (coalitionMoves C A s).image
          (fun mu => Vertex.boxChoice ⟨s, q, ⟨A, mu⟩⟩) ∪ {Vertex.bot}
  | .atom (s, .diamond q A) =>
      (coalitionMoves C (flipCoal A) s).image
          (fun nu => Vertex.diaChoice ⟨s, q, ⟨A, nu⟩⟩) ∪ {Vertex.top}
  | .boxChoice v =>
      (responseStates C v.2.2.1 v.1 v.2.2.2).image
          (fun t => Vertex.state (v.2.1, t)) ∪ {Vertex.top}
  | .diaChoice v =>
      (diamondResponseStates C v.2.2.1 v.1 v.2.2.2).image
          (fun t => Vertex.state (v.2.1, t)) ∪ {Vertex.bot}
  | .top => {Vertex.top}
  | .bot => {Vertex.bot}

/-- Every executable position has at least one successor. -/
theorem successors_nonempty [Fintype Agt] [DecidableEq Agt]
    [Fintype S] [DecidableEq S] (letter : S → P → Bool) (v : Vertex C p) :
    (successors C p letter v).Nonempty := by
  cases v with
  | state qs => exact ⟨.bot, by simp [successors]⟩
  | support sh => exact ⟨.top, by simp [successors]⟩
  | atom sa =>
      rcases sa with ⟨s, a⟩
      cases a with
      | silent q => exact ⟨.state (q, s), by simp [successors]⟩
      | box q A => exact ⟨.bot, by simp [successors]⟩
      | diamond q A => exact ⟨.top, by simp [successors]⟩
  | boxChoice v => exact ⟨.top, by simp [successors]⟩
  | diaChoice v => exact ⟨.bot, by simp [successors]⟩
  | top => exact ⟨.top, by simp [successors]⟩
  | bot => exact ⟨.bot, by simp [successors]⟩

/-- Ownership is exactly the ownership of the decoded semantic vertex. -/
theorem ownerAcc_correct (v : Vertex C p) :
    ownerAcc C p v = true ↔
      (acgArena C (programACG decodeCoal flipCoal p)).V_acc (decodeVertex C p v) := by
  cases v with
  | state qs => simp [ownerAcc, decodeVertex, acgArena]
  | support sh => simp [ownerAcc, decodeVertex, acgArena]
  | atom sa =>
      rcases sa with ⟨s, a⟩
      cases a <;> simp [ownerAcc, decodeVertex, acgArena, Atom.decode]
  | boxChoice v => simp [ownerAcc, decodeVertex, acgArena]
  | diaChoice v => simp [ownerAcc, decodeVertex, acgArena]
  | top => simp [ownerAcc, decodeVertex, acgArena]
  | bot => simp [ownerAcc, decodeVertex, acgArena]

/-- Büchi membership is exactly the semantic Büchi predicate after decoding. -/
theorem buchiBit_correct (v : Vertex C p) :
    buchiBit C p v = true ↔
      acgBuchiSet (programACG decodeCoal flipCoal p) (decodeVertex C p v) := by
  cases v <;> simp [buchiBit, decodeVertex, acgBuchiSet, programACG]

/-- Every enumerated executable edge is a genuine edge of the existing semantic
acceptance arena. This is local edge soundness, not yet a global equivalence of
games because semantic `modelPos` permits arbitrary satisfying predicates. -/
theorem successor_sound [Fintype Agt] [DecidableEq Agt]
    [Fintype S] [DecidableEq S]
    (letter : S → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a)
    {v w : Vertex C p} (hw : w ∈ successors C p letter v) :
    acgE C (programACG decodeCoal flipCoal p) (decodeVertex C p v) (decodeVertex C p w) := by
  cases v with
  | state qs =>
      rcases qs with ⟨q, s⟩
      simp only [successors, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
      rcases hw with ⟨H, hH, rfl⟩ | rfl
      · change s = s ∧ evalPosBool (supportPred p H)
          ((programACG decodeCoal flipCoal p).delta q (C.labeling s))
        refine ⟨rfl, ?_⟩
        have hEval : evalPosBool (supportPred p H)
            ((programACG decodeCoal flipCoal p).delta q
              (fun a => letter s a = true)) := by
          apply (programSupports_coverage decodeCoal flipCoal p q (letter s)
            (supportPred p H)).2
          exact ⟨H, hH, fun a ha => ⟨a, ha, rfl⟩⟩
        have hsigma : (fun a => letter s a = true) = C.labeling s := by
          funext a
          exact propext (hletter s a)
        simpa only [hsigma] using hEval
      · trivial
  | support sh =>
      rcases sh with ⟨s, H⟩
      simp only [successors, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
      rcases hw with ⟨a, ha, rfl⟩ | rfl
      · exact ⟨rfl, a, ha, rfl⟩
      · trivial
  | atom sa =>
      rcases sa with ⟨s, a⟩
      cases a with
      | silent q =>
          simp only [successors, Finset.mem_singleton] at hw
          subst w
          exact ⟨rfl, rfl⟩
      | box q A =>
          simp only [successors, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
          rcases hw with ⟨mu, _, rfl⟩ | rfl
          · exact ⟨rfl, rfl, rfl⟩
          · trivial
      | diamond q A =>
          simp only [successors, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
          rcases hw with ⟨nu, _, rfl⟩ | rfl
          · exact ⟨rfl, rfl, rfl⟩
          · trivial
  | boxChoice x =>
      rcases x with ⟨s, q, A, mu⟩
      simp only [successors, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
      rcases hw with ⟨t, ht, rfl⟩ | rfl
      · apply (acg_box_response_iff C (programACG decodeCoal flipCoal p)
          q s t (decodeCoal A) (decodeCoalition C A s mu)).2
        exact (mem_responseStates_iff C A s t mu).1 ht
      · trivial
  | diaChoice x =>
      rcases x with ⟨s, q, A, nu⟩
      simp only [successors, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
      rcases hw with ⟨t, ht, rfl⟩ | rfl
      · apply (acg_diamond_response_iff C (programACG decodeCoal flipCoal p)
          q s t (decodeCoal A) (decodeComplement C A s nu)).2
        exact (mem_diamondResponseStates_iff C A s t nu).1 ht
      · trivial
  | top =>
      simp only [successors, Finset.mem_singleton] at hw
      subst w
      trivial
  | bot =>
      simp only [successors, Finset.mem_singleton] at hw
      subst w
      trivial

/-- Silent executable atoms preserve the CGS state exactly. -/
theorem silent_successors [Fintype Agt] [DecidableEq Agt]
    [Fintype S] [DecidableEq S] (letter : S → P → Bool)
    (s : S) (q : Q p) :
    successors C p letter (.atom (s, .silent q)) = {.state (q, s)} := by
  rfl

#print axioms mem_supportCodes
#print axioms mem_boxChoiceCodes
#print axioms mem_diaChoiceCodes
#print axioms successors_nonempty
#print axioms ownerAcc_correct
#print axioms buchiBit_correct
#print axioms successor_sound
#print axioms silent_successors

end ACGFiniteArena