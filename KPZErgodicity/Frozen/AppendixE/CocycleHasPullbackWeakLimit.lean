module

public import KPZErgodicity.Frozen.AppendixE.CocyclePushforward

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- `def-mu`: the pullback measures converge weakly along every prescribed divergent
sequence. The full-probability event may depend on that sequence. -/
def Cocycle.has_pullback_weak_limit
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {𝔓 : MeasureTheory.Measure Ω}
    {B : KPZErgodicity.AppendixE.WhiteNoiseBase 𝔓} (D : Cocycle (X := X) B)
    (P : ProbabilityMeasure X)
    (μ : Ω → ProbabilityMeasure X) : Prop :=
  ∀ τ : ℕ → ℝ≥0, Tendsto τ atTop atTop → ∀ᵐ ω ∂𝔓,
    Tendsto (fun n => D.pushforward (τ n) (B.theta (-(τ n : ℝ)) ω) P)
      atTop (nhds (μ ω))

end KPZErgodicity.AppendixE

end
