-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixE.CocycleIsStationary
public import KPZErgodicity.Frozen.AppendixE.CocycleIsInvariant
public import KPZErgodicity.Frozen.AppendixE.IsMarkovian
public import KPZErgodicity.Frozen.AppendixE.CocycleHasConditionalCovariance
public import KPZErgodicity.Frozen.AppendixE.CocycleHasPullbackWeakLimit

import KPZErgodicity.AppendixE.Provider.PullbackLimitAndCovariance

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- `def-mu`, `Th-inv`, `skew`: one past conditional-law version works for every prescribed
divergent sequence. The sequence is quantified before the a.e. convergence event.
Covariance is asserted separately for each fixed positive time. -/
theorem pullback_limit_and_covariance
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] [PolishSpace X] [Nonempty X]
    {𝔓 : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure 𝔓]
    {B : KPZErgodicity.AppendixE.WhiteNoiseBase 𝔓} (D : Cocycle (X := X) B)
    (P : ProbabilityMeasure X) (hP : D.is_stationary P) :
    ∃ μ : Ω → ProbabilityMeasure X,
      Measurable[B.pastField, borel (ProbabilityMeasure X)] μ ∧
      D.has_pullback_weak_limit P μ ∧ D.has_conditional_covariance μ ∧
      ∃ ρ : Measure (Ω × X), is_conditional_law (𝔓 := 𝔓) ρ μ ∧
        D.is_invariant ρ ∧ is_markovian B ρ ∧ ρ.map Prod.snd = (P : Measure X) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixE.pullback_limit_and_covariance_provider D P hP
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.AppendixE

end
-- FROZEN_ANCHOR_SUFFIX_END
