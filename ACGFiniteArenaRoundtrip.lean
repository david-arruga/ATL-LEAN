import ACGFiniteAdjacency

/-!
Local round-trip completeness for the executable ACG × CGS arena.

`ACGFiniteArena.successor_sound` already proves that every executable edge
decodes to a semantic `acgE` edge.  The theorem below proves the converse at
every executable phase except `state`: once a concrete support has been chosen,
all semantic continuations are represented by executable successors.

The excluded state phase is intentional.  The full semantic game permits an
arbitrary Prop-valued satisfying model there, whereas the executable arena
keeps only exact minimal finite supports.  Showing that this restriction
preserves winning strategies is the next global obligation; it is not assumed
here.
-/
namespace ACGFiniteArenaRoundtrip

open ATLExecutable ACGExecutableTransition ACGFiniteMoves
open ACGFiniteArena

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

/-- Every semantic continuation of a decoded executable vertex is represented
by an executable successor, except at the state/model-selection phase. -/
theorem successor_complete_nonstate
    (letter : S → P → Bool) {v : Vertex C p}
    (hstate : ∀ q s, v ≠ Vertex.state (q, s))
    {z : ACGGamePos C (ProgramState p)}
    (hz : acgE C (programACG decodeCoal flipCoal p) (decodeVertex C p v) z) :
    ∃ w, w ∈ successors C p letter v ∧ decodeVertex C p w = z := by
  cases v with
  | state qs =>
      rcases qs with ⟨q, s⟩
      exact False.elim (hstate q s rfl)
  | support sh =>
      rcases sh with ⟨s, H⟩
      cases z with
      | atomPos t a =>
          change s = t ∧ supportPred p H a at hz
          rcases hz with ⟨rfl, x, hx, hdecode⟩
          refine ⟨Vertex.atom (s, x), ?_, ?_⟩
          · simp [successors, hx]
          · simp [decodeVertex, hdecode]
      | topPos =>
          exact ⟨Vertex.top, by simp [successors], rfl⟩
      | statePos _ _ => simp [decodeVertex, acgE] at hz
      | modelPos _ _ => simp [decodeVertex, acgE] at hz
      | boxChoice _ _ _ _ => simp [decodeVertex, acgE] at hz
      | diaChoice _ _ _ _ => simp [decodeVertex, acgE] at hz
      | botPos => simp [decodeVertex, acgE] at hz
  | atom sa =>
      rcases sa with ⟨s, a⟩
      cases a with
      | silent q =>
          cases z with
          | statePos r t =>
              change r = q ∧ t = s at hz
              rcases hz with ⟨rfl, rfl⟩
              exact ⟨Vertex.state (q, s), by simp [successors], rfl⟩
          | modelPos _ _ => simp [decodeVertex, Atom.decode, acgE] at hz
          | atomPos _ _ => simp [decodeVertex, Atom.decode, acgE] at hz
          | boxChoice _ _ _ _ => simp [decodeVertex, Atom.decode, acgE] at hz
          | diaChoice _ _ _ _ => simp [decodeVertex, Atom.decode, acgE] at hz
          | topPos => simp [decodeVertex, Atom.decode, acgE] at hz
          | botPos => simp [decodeVertex, Atom.decode, acgE] at hz
      | box q A =>
          cases z with
          | boxChoice t r B mu =>
              change s = t ∧ q = r ∧ decodeCoal A = B at hz
              rcases hz with ⟨rfl, rfl, hB⟩
              subst B
              let code : CoalitionMoveCode C A s := encodeCoalition C A s mu
              refine ⟨Vertex.boxChoice ⟨s, q, ⟨A, code⟩⟩, ?_, ?_⟩
              · simp [successors, code]
              · simp [decodeVertex, code]
          | botPos =>
              exact ⟨Vertex.bot, by simp [successors], rfl⟩
          | statePos _ _ => simp [decodeVertex, Atom.decode, acgE] at hz
          | modelPos _ _ => simp [decodeVertex, Atom.decode, acgE] at hz
          | atomPos _ _ => simp [decodeVertex, Atom.decode, acgE] at hz
          | diaChoice _ _ _ _ => simp [decodeVertex, Atom.decode, acgE] at hz
          | topPos => simp [decodeVertex, Atom.decode, acgE] at hz
      | diamond q A =>
          cases z with
          | diaChoice t r B nu =>
              change s = t ∧ q = r ∧ decodeCoal A = B at hz
              rcases hz with ⟨rfl, rfl, hB⟩
              subst B
              let code : CoalitionMoveCode C (flipCoal A) s :=
                encodeComplement C A s nu
              refine ⟨Vertex.diaChoice ⟨s, q, ⟨A, code⟩⟩, ?_, ?_⟩
              · simp [successors, code]
              · simp [decodeVertex, code]
          | topPos =>
              exact ⟨Vertex.top, by simp [successors], rfl⟩
          | statePos _ _ => simp [decodeVertex, Atom.decode, acgE] at hz
          | modelPos _ _ => simp [decodeVertex, Atom.decode, acgE] at hz
          | atomPos _ _ => simp [decodeVertex, Atom.decode, acgE] at hz
          | boxChoice _ _ _ _ => simp [decodeVertex, Atom.decode, acgE] at hz
          | botPos => simp [decodeVertex, Atom.decode, acgE] at hz
  | boxChoice x =>
      rcases x with ⟨s, q, A, mu⟩
      cases z with
      | statePos r t =>
          change r = q ∧ ∃ nu : CoalitionMove C (complement (decodeCoal A)) s,
            t = C.tau s (combineMoves C (decodeCoal A) s
              (decodeCoalition C A s mu) nu) at hz
          rcases hz with ⟨rfl, hresp⟩
          have hm : moveOutcome C (decodeCoal A) s
              (decodeCoalition C A s mu) t :=
            (acg_box_response_iff C (programACG decodeCoal flipCoal p)
              q s t (decodeCoal A) (decodeCoalition C A s mu)).1
              ⟨rfl, hresp⟩
          have ht : t ∈ responseStates C A s mu :=
            (mem_responseStates_iff C A s t mu).2 hm
          refine ⟨Vertex.state (q, t), ?_, rfl⟩
          simp [successors, ht]
      | topPos =>
          exact ⟨Vertex.top, by simp [successors], rfl⟩
      | statePos _ _ => contradiction
      | modelPos _ _ => simp [decodeVertex, acgE] at hz
      | atomPos _ _ => simp [decodeVertex, acgE] at hz
      | boxChoice _ _ _ _ => simp [decodeVertex, acgE] at hz
      | diaChoice _ _ _ _ => simp [decodeVertex, acgE] at hz
      | botPos => simp [decodeVertex, acgE] at hz
  | diaChoice x =>
      rcases x with ⟨s, q, A, nu⟩
      cases z with
      | statePos r t =>
          change r = q ∧ ∃ mu : CoalitionMove C (decodeCoal A) s,
            t = C.tau s (combineMoves C (decodeCoal A) s mu
              (decodeComplement C A s nu)) at hz
          rcases hz with ⟨rfl, hresp⟩
          have hm : moveOutcome C (fun a => ¬ decodeCoal A a) s
              (decodeComplement C A s nu) t :=
            (acg_diamond_response_iff C (programACG decodeCoal flipCoal p)
              q s t (decodeCoal A) (decodeComplement C A s nu)).1
              ⟨rfl, hresp⟩
          have ht : t ∈ diamondResponseStates C A s nu :=
            (mem_diamondResponseStates_iff C A s t nu).2 hm
          refine ⟨Vertex.state (q, t), ?_, rfl⟩
          simp [successors, ht]
      | botPos =>
          exact ⟨Vertex.bot, by simp [successors], rfl⟩
      | statePos _ _ => contradiction
      | modelPos _ _ => simp [decodeVertex, acgE] at hz
      | atomPos _ _ => simp [decodeVertex, acgE] at hz
      | boxChoice _ _ _ _ => simp [decodeVertex, acgE] at hz
      | diaChoice _ _ _ _ => simp [decodeVertex, acgE] at hz
      | topPos => simp [decodeVertex, acgE] at hz
  | top =>
      have hz' := (acgE_top_iff C (programACG decodeCoal flipCoal p) z).1 hz
      subst z
      exact ⟨Vertex.top, by simp [successors], rfl⟩
  | bot =>
      have hz' := (acgE_bot_iff C (programACG decodeCoal flipCoal p) z).1 hz
      subst z
      exact ⟨Vertex.bot, by simp [successors], rfl⟩

#print axioms successor_complete_nonstate

end ACGFiniteArenaRoundtrip
