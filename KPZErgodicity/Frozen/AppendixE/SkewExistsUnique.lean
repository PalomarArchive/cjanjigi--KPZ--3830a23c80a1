-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixE.IsConditionalLaw

import KPZErgodicity.AppendixE.Provider.SkewExistsUnique

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- `skew`: a measurable probability kernel characterizes exactly one joint probability.
The integral identity and all its integrability conditions are in `is_conditional_law`. -/
theorem skew_exists_unique
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] [PolishSpace X] [Nonempty X]
    {𝔓 : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure 𝔓]
    (μ : Ω → ProbabilityMeasure X) (hμ : Measurable μ) :
    ∃! ρ : Measure (Ω × X), IsProbabilityMeasure ρ ∧
      is_conditional_law (𝔓 := 𝔓) ρ μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixE.skew_exists_unique_provider μ hμ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.AppendixE

end
-- FROZEN_ANCHOR_SUFFIX_END
