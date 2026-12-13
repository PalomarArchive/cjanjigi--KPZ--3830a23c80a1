module

public import KPZErgodicity.Frozen.AppendixE.WhiteNoiseBasePastField

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- `E1.iii`: every bounded measurable state test has a past-measurable conditional
integral. Integrability is included for every conditional probability. -/
def has_past_measurable_tests
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
    {𝔓 : MeasureTheory.Measure Ω}
    (B : WhiteNoiseBase 𝔓)
    (μ : Ω → ProbabilityMeasure X) : Prop :=
  ∀ Φ : X → ℝ, Measurable Φ → (∃ C : ℝ, ∀ x, |Φ x| ≤ C) →
    (∀ ω, Integrable Φ (μ ω : Measure X)) ∧
    Measurable[B.pastField] (fun ω => ∫ x, Φ x ∂(μ ω : Measure X))

end KPZErgodicity.AppendixE

end
