module

public import GaussianAnalysis.Isonormal.Defs
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# White noise based on a measure
-/

@[expose] public section

namespace GaussianAnalysis

open MeasureTheory

/-- `W` is a white noise based on the measure `μ`: an isonormal Gaussian process indexed by
`L²(μ)` (Nualart 2006, §1.1.2, where `W(A) = W(1_A)`). No condition on `μ` is imposed. -/
def IsWhiteNoise {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    (μ : Measure T) (P : Measure Ω) (W : Lp ℝ 2 μ → Ω → ℝ) : Prop :=
  IsIsonormalProcess P W

end GaussianAnalysis

end
