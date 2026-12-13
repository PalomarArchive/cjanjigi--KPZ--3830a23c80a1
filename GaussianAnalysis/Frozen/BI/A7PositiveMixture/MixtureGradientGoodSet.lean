module

public import GaussianAnalysis.Frozen.BI.A7PositiveMixture.MixtureValueGoodSet
public import Mathlib.Analysis.Calculus.Gradient.Basic

@[expose] public section

open InnerProductSpace
universe u v

namespace GaussianAnalysis

def mixtureGradientGoodSet {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (z : E → ℝ) (b0 : ℝ) : Set E :=
  {b | b ∈ mixtureValueGoodSet z ∧ ‖gradient z b‖ ≤ b0}

end GaussianAnalysis

end
