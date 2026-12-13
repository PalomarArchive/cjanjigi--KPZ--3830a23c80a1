module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

open scoped NNReal

namespace PathLaws.StochasticIntegral

noncomputable def brownianExponential
    {Ω ι : Type*} {T : ℝ≥0}
    (B : Set.Iic T → Ω → EuclideanSpace ℝ ι) (i : ι) (c γ : ℝ)
    (u : Set.Iic T) (ω : Ω) : ℝ :=
  Real.exp (c * (u.1 : ℝ) + γ * B u ω i)

end PathLaws.StochasticIntegral

end
