module

public import Mathlib.Basic.NNReal.Defs

@[expose] public section

open scoped NNReal

namespace PathLaws.StochasticIntegral

def deterministicKernelTriangle (a b : ℝ≥0) : Set (ℝ × ℝ) :=
  {z | (a : ℝ) ≤ z.2 ∧ z.2 ≤ z.1 ∧ z.1 ≤ (b : ℝ)}

end PathLaws.StochasticIntegral

end
