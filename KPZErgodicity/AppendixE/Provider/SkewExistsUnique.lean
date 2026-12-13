module

public import KPZErgodicity.AppendixE.ConditionalLaws

/-! The invariant joint law determined by a covariant conditional family (`skew`). -/

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- `skew`: a measurable probability kernel determines exactly one joint probability. -/
theorem skew_exists_unique_provider
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] [PolishSpace X] [Nonempty X]
    {𝔓 : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure 𝔓]
    (μ : Ω → ProbabilityMeasure X) (hμ : Measurable μ) :
    ∃! ρ : Measure (Ω × X), IsProbabilityMeasure ρ ∧
      is_conditional_law (𝔓 := 𝔓) ρ μ := by
  -- Construct the joint probability by the composite product.
  refine ⟨𝔓 ⊗ₘ conditionalKernel μ hμ,
    ⟨inferInstance, is_conditional_law_compProd 𝔓 μ hμ⟩, ?_⟩
  -- Bounded indicator tests identify every competing probability.
  intro ρ hρ
  let := hρ.1
  exact eq_compProd_of_is_conditional_law hρ.2

end KPZErgodicity.AppendixE

end
