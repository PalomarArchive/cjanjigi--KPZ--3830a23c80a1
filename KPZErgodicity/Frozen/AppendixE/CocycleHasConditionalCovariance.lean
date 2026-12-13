module

public import KPZErgodicity.Frozen.AppendixE.CocyclePushforward

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- `Th-inv`: conditional-law covariance, with a separate a.e. equality of whole
probability measures for each fixed positive time. -/
def Cocycle.has_conditional_covariance
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [MeasurableSpace X]
    {𝔓 : MeasureTheory.Measure Ω} {B : KPZErgodicity.AppendixE.WhiteNoiseBase 𝔓}
    (D : Cocycle (X := X) B)
    (μ : Ω → ProbabilityMeasure X) : Prop :=
  ∀ t : ℝ≥0, 0 < t → ∀ᵐ ω ∂𝔓,
    D.pushforward t ω (μ ω) = μ (B.theta (t : ℝ) ω)

end KPZErgodicity.AppendixE

end
