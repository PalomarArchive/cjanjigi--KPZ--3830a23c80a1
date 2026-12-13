-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixE.IsConditionalLaw

import KPZErgodicity.AppendixE.Provider.ConditionalLawExistsAeUnique

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- `app:RDS`: disintegration over the base exists and its probability-valued version
is unique up to one almost-sure equality of whole measures. -/
theorem conditional_law_exists_ae_unique
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] [PolishSpace X] [Nonempty X]
    {𝔓 : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure 𝔓]
    (ρ : Measure (Ω × X))
    (hρ : IsProbabilityMeasure ρ) (hbase : ρ.map Prod.fst = 𝔓) :
    ∃ μ : Ω → ProbabilityMeasure X, is_conditional_law (𝔓 := 𝔓) ρ μ ∧
      ∀ ν : Ω → ProbabilityMeasure X, is_conditional_law (𝔓 := 𝔓) ρ ν →
        μ =ᵐ[𝔓] ν :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixE.conditional_law_exists_ae_unique_provider ρ hρ hbase
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.AppendixE

end
-- FROZEN_ANCHOR_SUFFIX_END
