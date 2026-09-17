import Games

/-!
Disjointness between a positional Accept winner and a historical Reject winner.

`Games.winningRegions_disjoint` treats two positional strategies.  For the
finite-to-semantic ACG transport the Reject strategy naturally carries the
finite arena index as history-reconstructed memory.  The result below pairs a
positional Accept strategy with such a historical Reject strategy directly; it
does not assume positional determinacy for the semantic arena.
-/
namespace HistoricalGameDisjoint

/-- The unique play obtained by using the positional Accept strategy at
Accept-owned vertices and the historical Reject strategy at Reject-owned
vertices. -/
noncomputable def pairedPosHistoryPlay {V : Type} (A : Arena V)
    (sigma : MemorylessStrategy V) (tau : HistoryStrategy V) (v : V) :
    GamePlay V
  | 0 => v
  | n + 1 =>
      if A.V_acc (pairedPosHistoryPlay A sigma tau v n) then
        sigma (pairedPosHistoryPlay A sigma tau v n)
      else
        tau ((List.range n).map (pairedPosHistoryPlay A sigma tau v))
          (pairedPosHistoryPlay A sigma tau v n)

/-- The paired play is simultaneously consistent with the positional Accept
strategy and the historical Reject strategy. -/
theorem pairedPosHistoryPlay_consistent {V : Type} (A : Arena V)
    (sigma : MemorylessStrategy V) (tau : HistoryStrategy V) (v : V)
    (hs : validMemorylessStrategy A A.V_acc sigma)
    (ht : validHistoryStrategy A A.V_rej tau) :
    playConsistentAcc A sigma (pairedPosHistoryPlay A sigma tau v) ∧
      historyPlayConsistent A A.V_rej tau (pairedPosHistoryPlay A sigma tau v) := by
  let rho := pairedPosHistoryPlay A sigma tau v
  have hvalid : validPlay A rho := by
    intro n
    change A.E (rho n) (rho (n + 1))
    change A.E (rho n)
      (if A.V_acc (rho n) then sigma (rho n)
       else tau ((List.range n).map rho) (rho n))
    by_cases ha : A.V_acc (rho n)
    · rw [if_pos ha]
      exact hs (rho n) ha
    · rw [if_neg ha]
      exact ht ((List.range n).map rho) (rho n)
        (arena_rej_of_not_acc A (rho n) ha)
  refine ⟨⟨hvalid, ?_⟩, ⟨hvalid, ?_⟩⟩
  · intro n ha
    change (if A.V_acc (rho n) then sigma (rho n)
      else tau ((List.range n).map rho) (rho n)) = sigma (rho n)
    rw [if_pos ha]
  · intro n hr
    have hna : ¬ A.V_acc (rho n) := by
      intro ha
      exact arena_owners_disjoint A (rho n) ⟨ha, hr⟩
    change (if A.V_acc (rho n) then sigma (rho n)
      else tau ((List.range n).map rho) (rho n)) =
        tau ((List.range n).map rho) (rho n)
    rw [if_neg hna]

/-- Positional Accept victory and historical Reject victory are disjoint from
one and the same start vertex. -/
theorem positionalAcc_historyRej_disjoint {V : Type} (G : Game V) (v : V) :
    ¬ (WinningRegionAcc G v ∧
      ∃ tau : HistoryStrategy V, HistoryWinningStrategyRej G tau v) := by
  rintro ⟨⟨sigma, hs⟩, ⟨tau, ht⟩⟩
  let rho := pairedPosHistoryPlay G.arena sigma tau v
  have hc := pairedPosHistoryPlay_consistent G.arena sigma tau v hs.1 ht.1
  have hz : rho 0 = v := rfl
  have hw := hs.2 rho ⟨hz, hc.1⟩
  exact ht.2 rho ⟨hz, hc.2⟩ hw

#print axioms pairedPosHistoryPlay_consistent
#print axioms positionalAcc_historyRej_disjoint

end HistoricalGameDisjoint
