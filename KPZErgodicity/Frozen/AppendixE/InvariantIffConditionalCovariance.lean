-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixE.CocycleIsInvariant
public import KPZErgodicity.Frozen.AppendixE.IsConditionalLaw
public import KPZErgodicity.Frozen.AppendixE.CocycleHasConditionalCovariance

import KPZErgodicity.AppendixE.Provider.InvariantIffConditionalCovariance

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- `app:RDS`: skew invariance is equivalent to fixed-time covariance of the conditional law. -/
theorem invariant_iff_conditional_covariance
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] [PolishSpace X] [Nonempty X]
    {𝔓 : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure 𝔓]
    {B : KPZErgodicity.AppendixE.WhiteNoiseBase 𝔓} (D : Cocycle (X := X) B)
    (ρ : Measure (Ω × X))
    (hρ : IsProbabilityMeasure ρ) (hbase : ρ.map Prod.fst = 𝔓)
    (μ : Ω → ProbabilityMeasure X) (hμ : is_conditional_law (𝔓 := 𝔓) ρ μ) :
    D.is_invariant ρ ↔ D.has_conditional_covariance μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixE.invariant_iff_conditional_covariance_provider D ρ hρ hbase μ hμ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.AppendixE

end
-- FROZEN_ANCHOR_SUFFIX_END
