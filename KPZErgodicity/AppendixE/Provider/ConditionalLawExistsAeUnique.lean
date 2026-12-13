module

public import KPZErgodicity.AppendixE.ConditionalLaws

/-! Appendix E disintegration through the general bounded-test conditional-law API (`app:RDS`). -/

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- `app:RDS`: disintegration over the base exists and is unique as a whole measure almost surely. -/
theorem conditional_law_exists_ae_unique_provider
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] [PolishSpace X] [Nonempty X]
    {𝔓 : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure 𝔓]
    (ρ : Measure (Ω × X))
    (hρ : IsProbabilityMeasure ρ) (hbase : ρ.map Prod.fst = 𝔓) :
    ∃ μ : Ω → ProbabilityMeasure X, is_conditional_law (𝔓 := 𝔓) ρ μ ∧
      ∀ ν : Ω → ProbabilityMeasure X, is_conditional_law (𝔓 := 𝔓) ρ ν →
        μ =ᵐ[𝔓] ν := by
  exact RandomDynamicalSystems.conditional_law_exists_ae_unique ρ hρ hbase

end KPZErgodicity.AppendixE

end
