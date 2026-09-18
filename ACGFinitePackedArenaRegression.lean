import ACGFinitePackedArena
import ACGFiniteGlobalRowsRegression

/-!
Concrete kernel-checked computations through the new packaging code. The false
letter is a structural alternate input and is not claimed to encode model's
constant-True mathematical labelling. These finite examples are not the proof
of the generic construction contract and do not certify the separate Python code.
-/
namespace ACGFinitePackedArenaRegression

open ACGFiniteGlobalRowsRegression ACGFinitePackedArena

set_option maxRecDepth 10000

def built (b : Bool) :=
  prepareArenaTimed model program 1 prep access rowPrices listing (fun _ _ => b)

example : (built true).1.1 = 23 := by decide
example : (built true).1.2.arena.owner.toList.length = 23 := by decide
example : (built true).1.2.buchi.toList.length = 23 := by decide
example : (built true).1.2.arena.succ.toList.flatten.length = 40 := by decide
example : (built false).1.2.arena.succ.toList.flatten.length = 40 := by decide

/-- These execute the existing solver on the NEWLY constructed input.
Index zero is the concrete model's initial state/polarity in this regression. -/
example : (BuchiSolver.Indexed.solveMask (built true).1.2.arena
    (built true).1.2.buchi)[0]? = some true := by decide
example : (BuchiSolver.Indexed.solveMask (built false).1.2.arena
    (built false).1.2.buchi)[0]? = some false := by decide

theorem concrete_packing_bound :
    (built true).2 ≤ arenaBudget model program 1 prep access rowPrices listing
      (fun _ _ => true) :=
  prepareArenaTimed_bound model program 1 prep access rowPrices listing (fun _ _ => true)

#print axioms concrete_packing_bound

end ACGFinitePackedArenaRegression
