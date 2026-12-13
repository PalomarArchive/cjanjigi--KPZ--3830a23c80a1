module

public import Mathlib.Basic.Real.Basic

@[expose] public section

universe u v

namespace GaussianAnalysis

def mixtureValueGoodSet {E : Type u} (z : E → ℝ) : Set E :=
  {b | (1 : ℝ) / 2 ≤ z b}

end GaussianAnalysis

end
