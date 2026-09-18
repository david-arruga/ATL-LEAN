import ACGFiniteEdgeSize

/-!
Constructor-family out-degree sums for the executable ACG × CGS arena.

This module is intentionally separate from the exact `edgeCount -> outMass`
bridge.  It accumulates the already-verified local out-degree bounds over the
actual raw vertex families.
-/
namespace ACGFiniteEdgeFamilies

open ATLExecutable ACGExecutableTransition ACGFiniteArena ACGFiniteEnumeration
open ACGFiniteAdjacency ACGFiniteMoveVolume ACGFiniteVertexSize
open ACGFiniteEdgeLocal ACGFiniteEdgeSize

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

private theorem sum_map_le_mul_length {X : Type}
    (xs : List X) (f : X → Nat) (k : Nat)
    (h : ∀ x ∈ xs, f x ≤ k) :
    (xs.map f).sum ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx : f x ≤ k := h x (by simp)
      have hxs : ∀ y ∈ xs, f y ≤ k := by
        intro y hy
        exact h y (by simp [hy])
      simpa [Nat.succ_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        Nat.add_le_add hx (ih hxs)

/-- State vertices contribute at most three outgoing edges each. -/
theorem stateVertexList_outMass_le
    (E : Listing C) (letter : S → P → Bool) :
    outMass C p letter (stateVertexList C p E) ≤
      (modelStateCount C E * programStateCount p) * 3 := by
  unfold outMass
  have hlocal :
      ∀ v ∈ stateVertexList C p E, outDegree C p letter v ≤ 3 := by
    intro v hv
    unfold stateVertexList at hv
    rcases List.mem_flatMap.mp hv with ⟨s, hs, hv⟩
    rcases List.mem_map.mp hv with ⟨q, hq, rfl⟩
    exact outDegree_state_le_three C p letter q s
  have hsum := sum_map_le_mul_length
    (stateVertexList C p E) (outDegree C p letter) 3 hlocal
  exact hsum.trans
    (Nat.mul_le_mul_right 3 (stateVertexList_length_le C p E))

/-- Every listed support is a compiled minimal support, hence has degree at most
three; there are at most two supports per program-state / CGS-state pair. -/
theorem supportVertexList_outMass_le
    (E : Listing C) (letter : S → P → Bool) :
    outMass C p letter (supportVertexList C p E letter) ≤
      (modelStateCount C E * (programStateCount p * 2)) * 3 := by
  unfold outMass
  have hlocal :
      ∀ v ∈ supportVertexList C p E letter, outDegree C p letter v ≤ 3 := by
    intro v hv
    unfold supportVertexList at hv
    rcases List.mem_flatMap.mp hv with ⟨s, hs, hv⟩
    rcases List.mem_flatMap.mp hv with ⟨q, hq, hv⟩
    rcases List.mem_map.mp hv with ⟨H, hHL, rfl⟩
    have hH : H ∈ programSupports flipCoal p q (letter s) :=
      (mem_programSupportList_iff p q (letter s) H).1 hHL
    exact outDegree_compiled_support_le_three C p letter q s H hH
  have hsum := sum_map_le_mul_length
    (supportVertexList C p E letter) (outDegree C p letter) 3 hlocal
  exact hsum.trans
    (Nat.mul_le_mul_right 3 (supportVertexList_length_le C p E letter))


private theorem outMass_flatMap_le_sum {X : Type}
    (letter : S → P → Bool) (xs : List X)
    (g : X → List (Vertex C p)) (b : X → Nat)
    (h : ∀ x ∈ xs, outMass C p letter (g x) ≤ b x) :
    outMass C p letter (xs.flatMap g) ≤ (xs.map b).sum := by
  induction xs with
  | nil => simp [outMass]
  | cons x xs ih =>
      have hx := h x (by simp)
      have hxs : ∀ y ∈ xs, outMass C p letter (g y) ≤ b y := by
        intro y hy
        exact h y (by simp [hy])
      simpa [outMass, List.map_append, List.sum_append] using
        Nat.add_le_add hx (ih hxs)

private theorem sum_map_mul_left {X : Type}
    (xs : List X) (f : X → Nat) (k : Nat) :
    (xs.map (fun x => k * f x)).sum = k * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp [ih, Nat.mul_add]

/-- The generic atom universe at each model state has
`q * (1 + 2*c)` entries.  Every such atom has degree at most `d_s + 1`,
which is at most `2*d_s` because `d_s >= 1`. -/
theorem atomVertexList_outMass_le
    (E : Listing C) (letter : S → P → Bool) :
    outMass C p letter (atomVertexList C p E) ≤
      ((programStateCount p * (1 + 2 * coalitionCount C E)) * 2) *
        moveVolume C E := by
  let k := programStateCount p * (1 + 2 * coalitionCount C E)
  have hstate :
      ∀ s ∈ E.states,
        outMass C p letter
          ((atomCodeList C p E).map fun a => Vertex.atom (s, a)) ≤
        k * (2 * jointMoveCount C s) := by
    intro s hs
    unfold outMass
    have hdeg :
        ∀ v ∈ (atomCodeList C p E).map (fun a => Vertex.atom (s, a)),
          outDegree C p letter v ≤ 2 * jointMoveCount C s := by
      intro v hv
      rcases List.mem_map.mp hv with ⟨a, ha, rfl⟩
      have hlocal := outDegree_atom_le_joint_succ C p letter s a
      have hone := one_le_jointMoveCount C s
      omega
    have hsum := sum_map_le_mul_length
      ((atomCodeList C p E).map fun a => Vertex.atom (s, a))
      (outDegree C p letter) (2 * jointMoveCount C s) hdeg
    have hlen :
        ((atomCodeList C p E).map fun a => Vertex.atom (s, a)).length = k := by
      simp [k, atomCodeList_length C p E]
    simpa [hlen]
  have hflat := outMass_flatMap_le_sum C p letter E.states
    (fun s => (atomCodeList C p E).map fun a => Vertex.atom (s, a))
    (fun s => k * (2 * jointMoveCount C s)) hstate
  have hsum :
      (E.states.map (fun s => k * (2 * jointMoveCount C s))).sum =
        (k * 2) * moveVolume C E := by
    calc
      _ = (E.states.map (fun s => (k * 2) * jointMoveCount C s)).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro s hs
        simp [Nat.mul_assoc]
      _ = (k * 2) * (E.states.map (jointMoveCount C)).sum :=
        sum_map_mul_left E.states (jointMoveCount C) (k * 2)
      _ = (k * 2) * moveVolume C E := rfl
  simpa [atomVertexList, k] using hflat.trans_eq hsum

/-- The two explicit sinks contribute exactly two self-loop rows in the raw
enumeration. -/
@[simp] theorem sink_outMass
    (letter : S → P → Bool) :
    outMass C p letter ([Vertex.top, Vertex.bot] : List (Vertex C p)) = 2 := by
  simp [outMass, outDegree_top, outDegree_bot]

/-- Raw out-degree mass splits exactly along the five constructor families plus
the two sinks. -/
theorem raw_outMass_decompose
    (E : Listing C) (letter : S → P → Bool) :
    outMass C p letter (rawVertexList C p E letter) =
      outMass C p letter (stateVertexList C p E) +
      outMass C p letter (supportVertexList C p E letter) +
      outMass C p letter (atomVertexList C p E) +
      outMass C p letter (boxVertexList C p E) +
      outMass C p letter (diaVertexList C p E) + 2 := by
  simp [outMass, rawVertexList, List.map_append, List.sum_append,
    outDegree_top, outDegree_bot, Nat.add_assoc]

#print axioms stateVertexList_outMass_le
#print axioms supportVertexList_outMass_le
#print axioms sink_outMass
#print axioms raw_outMass_decompose

end ACGFiniteEdgeFamilies
