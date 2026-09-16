import ACGFiniteMoves

/-!
Finite executable vertices and local successor enumeration for the compiled
ACG × finite CGS acceptance arena.

The semantic game contains arbitrary Prop-valued model vertices. Those cannot
be enumerated directly. Executable model vertices therefore store one of the
exact finite supports produced by `programSupports`.

This module deliberately builds a concrete LIST of vertices for the supplied
finite CGS and Boolean labelling. It does not manufacture a global `Fintype`
for every syntactically possible `Vertex`. The next refinement may index this
closed concrete list by `Fin n` for the verified Büchi solver.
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

/-- Enumerate all legal executable successors. Lists are sufficient here and
avoid imposing a global decidable equality on the dependent vertex payloads. -/
def successors [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]
    (letter : S → P → Bool) : Vertex C p → List (Vertex C p)
  | .state qs =>
      (programSupports flipCoal p qs.1 (letter qs.2)).toList.map
          (fun H => Vertex.support (qs.2, H)) ++ [.bot]
  | .support sh =>
      sh.2.toList.map (fun a => Vertex.atom (sh.1, a)) ++ [.top]
  | .atom (s, .silent q) => [.state (q, s)]
  | .atom (s, .box q A) =>
      (coalitionMoves C A s).toList.map
          (fun mu => Vertex.boxChoice ⟨s, q, ⟨A, mu⟩⟩) ++ [.bot]
  | .atom (s, .diamond q A) =>
      (coalitionMoves C (flipCoal A) s).toList.map
          (fun nu => Vertex.diaChoice ⟨s, q, ⟨A, nu⟩⟩) ++ [.top]
  | .boxChoice v =>
      (responseStates C v.2.2.1 v.1 v.2.2.2).toList.map
          (fun t => Vertex.state (v.2.1, t)) ++ [.top]
  | .diaChoice v =>
      (diamondResponseStates C v.2.2.1 v.1 v.2.2.2).toList.map
          (fun t => Vertex.state (v.2.1, t)) ++ [.bot]
  | .top => [.top]
  | .bot => [.bot]

/-- All state vertices. -/
def stateVertices [Fintype S] : List (Vertex C p) :=
  (Finset.univ : Finset (Q p)).toList.flatMap fun q =>
    (Finset.univ : Finset S).toList.map fun s => .state (q, s)

/-- Exactly the support vertices emitted by a program transition at a CGS state. -/
def supportVertices [Fintype Agt] [DecidableEq Agt] [Fintype S]
    (letter : S → P → Bool) : List (Vertex C p) :=
  (Finset.univ : Finset (Q p)).toList.flatMap fun q =>
    (Finset.univ : Finset S).toList.flatMap fun s =>
      (programSupports flipCoal p q (letter s)).toList.map fun H => .support (s, H)

/-- All atom vertices over finite states. -/
def atomVertices [Fintype Agt] [DecidableEq Agt] [Fintype S] : List (Vertex C p) :=
  (Finset.univ : Finset S).toList.flatMap fun s =>
    (Finset.univ : Finset (ExecAtom p)).toList.map fun a => .atom (s, a)

/-- All legal box first-move vertices. -/
def boxVertices [Fintype Agt] [DecidableEq Agt] [Fintype S] : List (Vertex C p) :=
  (Finset.univ : Finset S).toList.flatMap fun s =>
    (Finset.univ : Finset (Q p)).toList.flatMap fun q =>
      (Finset.univ : Finset (CoalitionCode Agt)).toList.flatMap fun A =>
        (coalitionMoves C A s).toList.map fun mu => .boxChoice ⟨s, q, ⟨A, mu⟩⟩

/-- All legal diamond first-move vertices. -/
def diaVertices [Fintype Agt] [DecidableEq Agt] [Fintype S] : List (Vertex C p) :=
  (Finset.univ : Finset S).toList.flatMap fun s =>
    (Finset.univ : Finset (Q p)).toList.flatMap fun q =>
      (Finset.univ : Finset (CoalitionCode Agt)).toList.flatMap fun A =>
        (coalitionMoves C (flipCoal A) s).toList.map fun nu =>
          .diaChoice ⟨s, q, ⟨A, nu⟩⟩

/-- Concrete finite universe used by the executable arena for this input. -/
def vertices [Fintype Agt] [DecidableEq Agt] [Fintype S]
    (letter : S → P → Bool) : List (Vertex C p) :=
  stateVertices C p ++ supportVertices C p letter ++ atomVertices C p ++
    boxVertices C p ++ diaVertices C p ++ [.top, .bot]

@[simp] theorem state_mem_vertices [Fintype Agt] [DecidableEq Agt] [Fintype S]
    (letter : S → P → Bool) (q : Q p) (s : S) :
    Vertex.state (C := C) (p := p) (q, s) ∈ vertices C p letter := by
  simp [vertices, stateVertices]

@[simp] theorem support_mem_vertices [Fintype Agt] [DecidableEq Agt] [Fintype S]
    (letter : S → P → Bool) (q : Q p) (s : S) (H : Finset (ExecAtom p))
    (hH : H ∈ programSupports flipCoal p q (letter s)) :
    Vertex.support (C := C) (p := p) (s, H) ∈ vertices C p letter := by
  simp [vertices, supportVertices, hH]

@[simp] theorem atom_mem_vertices [Fintype Agt] [DecidableEq Agt] [Fintype S]
    (letter : S → P → Bool) (s : S) (a : ExecAtom p) :
    Vertex.atom (C := C) (p := p) (s, a) ∈ vertices C p letter := by
  simp [vertices, atomVertices]

@[simp] theorem box_mem_vertices [Fintype Agt] [DecidableEq Agt] [Fintype S]
    (letter : S → P → Bool) (s : S) (q : Q p) (A : CoalitionCode Agt)
    (mu : CoalitionMoveCode C A s) :
    Vertex.boxChoice (C := C) (p := p) ⟨s, q, ⟨A, mu⟩⟩ ∈ vertices C p letter := by
  simp [vertices, boxVertices, coalitionMoves]

@[simp] theorem dia_mem_vertices [Fintype Agt] [DecidableEq Agt] [Fintype S]
    (letter : S → P → Bool) (s : S) (q : Q p) (A : CoalitionCode Agt)
    (nu : CoalitionMoveCode C (flipCoal A) s) :
    Vertex.diaChoice (C := C) (p := p) ⟨s, q, ⟨A, nu⟩⟩ ∈ vertices C p letter := by
  simp [vertices, diaVertices, coalitionMoves]

@[simp] theorem top_mem_vertices [Fintype Agt] [DecidableEq Agt] [Fintype S]
    (letter : S → P → Bool) : Vertex.top (C := C) (p := p) ∈ vertices C p letter := by
  simp [vertices]

@[simp] theorem bot_mem_vertices [Fintype Agt] [DecidableEq Agt] [Fintype S]
    (letter : S → P → Bool) : Vertex.bot (C := C) (p := p) ∈ vertices C p letter := by
  simp [vertices]

/-- The concrete vertex universe is closed under the executable successor
function. This is the key prerequisite for indexing it by `Fin n`. -/
theorem successors_closed [Fintype Agt] [DecidableEq Agt]
    [Fintype S] [DecidableEq S] (letter : S → P → Bool)
    (v w : Vertex C p) (hw : w ∈ successors C p letter v) :
    w ∈ vertices C p letter := by
  cases v with
  | state qs =>
      rcases qs with ⟨q, s⟩
      simp [successors] at hw
      rcases hw with ⟨H, hH, rfl⟩ | rfl
      · exact support_mem_vertices C p letter q s H hH
      · exact bot_mem_vertices C p letter
  | support sh =>
      rcases sh with ⟨s, H⟩
      simp [successors] at hw
      rcases hw with ⟨a, ha, rfl⟩ | rfl
      · exact atom_mem_vertices C p letter s a
      · exact top_mem_vertices C p letter
  | atom sa =>
      rcases sa with ⟨s, a⟩
      cases a with
      | silent q =>
          simp [successors] at hw
          subst w
          exact state_mem_vertices C p letter q s
      | box q A =>
          simp [successors] at hw
          rcases hw with ⟨mu, hmu, rfl⟩ | rfl
          · exact box_mem_vertices C p letter s q A mu
          · exact bot_mem_vertices C p letter
      | diamond q A =>
          simp [successors] at hw
          rcases hw with ⟨nu, hnu, rfl⟩ | rfl
          · exact dia_mem_vertices C p letter s q A nu
          · exact top_mem_vertices C p letter
  | boxChoice x =>
      rcases x with ⟨s, q, A, mu⟩
      simp [successors] at hw
      rcases hw with ⟨t, ht, rfl⟩ | rfl
      · exact state_mem_vertices C p letter q t
      · exact top_mem_vertices C p letter
  | diaChoice x =>
      rcases x with ⟨s, q, A, nu⟩
      simp [successors] at hw
      rcases hw with ⟨t, ht, rfl⟩ | rfl
      · exact state_mem_vertices C p letter q t
      · exact bot_mem_vertices C p letter
  | top =>
      simp [successors] at hw
      subst w
      exact top_mem_vertices C p letter
  | bot =>
      simp [successors] at hw
      subst w
      exact bot_mem_vertices C p letter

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
  | boxChoice x => exact ⟨.top, by simp [successors]⟩
  | diaChoice x => exact ⟨.bot, by simp [successors]⟩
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
  | boxChoice x => simp [ownerAcc, decodeVertex, acgArena]
  | diaChoice x => simp [ownerAcc, decodeVertex, acgArena]
  | top => simp [ownerAcc, decodeVertex, acgArena]
  | bot => simp [ownerAcc, decodeVertex, acgArena]

/-- Büchi membership is exactly the semantic Büchi predicate after decoding. -/
theorem buchiBit_correct (v : Vertex C p) :
    buchiBit C p v = true ↔
      acgBuchiSet (programACG decodeCoal flipCoal p) (decodeVertex C p v) := by
  cases v <;> simp [buchiBit, decodeVertex, acgBuchiSet, programACG]

/-- Silent executable atoms preserve the CGS state exactly. -/
theorem silent_successors [Fintype Agt] [DecidableEq Agt]
    [Fintype S] [DecidableEq S] (letter : S → P → Bool)
    (s : S) (q : Q p) :
    successors C p letter (.atom (s, .silent q)) = [.state (q, s)] := by
  rfl

#print axioms successors_closed
#print axioms successors_nonempty
#print axioms ownerAcc_correct
#print axioms buchiBit_correct
#print axioms silent_successors

end ACGFiniteArena
