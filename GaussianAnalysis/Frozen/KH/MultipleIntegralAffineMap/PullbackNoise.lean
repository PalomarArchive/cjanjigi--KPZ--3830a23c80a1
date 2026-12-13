module

public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

open MeasureTheory

namespace GaussianAnalysis.Transform

def pullbackNoise {T Ω : Type*} [MeasurableSpace T] (μ : Measure T)
    (W : Lp ℝ 2 μ → Ω → ℝ) (S : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ) :
    Lp ℝ 2 μ → Ω → ℝ :=
  fun f => W (S f)

end GaussianAnalysis.Transform

end
