module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace HermiteSobolev

def groundHermite (x : ℝ) : ℝ :=
  (Real.pi ^ (1 / 4 : ℝ))⁻¹ * Real.exp (-(x ^ 2) / 2)

end HermiteSobolev

end

end
