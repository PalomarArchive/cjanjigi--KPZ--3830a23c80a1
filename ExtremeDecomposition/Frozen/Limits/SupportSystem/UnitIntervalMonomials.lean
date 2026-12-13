module

public import Mathlib.MeasureTheory.Constructions.UnitInterval

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

def unitIntervalMonomials : Set (unitInterval → ℝ) :=
  Set.range (fun (n : ℕ) (x : unitInterval) => (x : ℝ) ^ n)

end ExtremeDecomposition

end
