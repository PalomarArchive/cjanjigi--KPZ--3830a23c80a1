module

public import KPZErgodicity.Frozen.AppendixE.WhiteNoiseBasePastField
public import KPZErgodicity.Frozen.AppendixE.IsConditionalLaw

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- A joint law is Markovian when it has a past-measurable conditional-law version (`1to1`).
The probability-valued map is measured with the Borel field of the weak topology. -/
def is_markovian
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {𝔓 : MeasureTheory.Measure Ω}
    (B : WhiteNoiseBase 𝔓) (ρ : Measure (Ω × X)) : Prop :=
  ∃ μ : Ω → ProbabilityMeasure X,
    Measurable[B.pastField, borel (ProbabilityMeasure X)] μ ∧
    is_conditional_law (𝔓 := 𝔓) ρ μ

end KPZErgodicity.AppendixE

end
