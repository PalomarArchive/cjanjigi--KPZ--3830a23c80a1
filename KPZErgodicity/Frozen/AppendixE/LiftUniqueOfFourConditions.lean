-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixE.CocycleIsStationary
public import KPZErgodicity.Frozen.AppendixE.CocycleIsInvariant
public import KPZErgodicity.Frozen.AppendixE.IsMarkovian
public import KPZErgodicity.Frozen.AppendixE.HasPastMeasurableTests

import KPZErgodicity.AppendixE.Provider.LiftUniqueOfFourConditions

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- `E1.i`–`E1.iv`: the four printed uniqueness conditions determine the lift.
The third condition is written using all bounded measurable state tests, as in the source. -/
theorem lift_unique_of_four_conditions
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] [PolishSpace X] [Nonempty X]
    {𝔓 : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure 𝔓]
    {B : KPZErgodicity.AppendixE.WhiteNoiseBase 𝔓} (D : Cocycle (X := X) B)
    (P : ProbabilityMeasure X) (hP : D.is_stationary P)
    (ρ ρ' : Measure (Ω × X))
    (hρ : D.is_invariant ρ) (hM : is_markovian B ρ)
    (hρP : ρ.map Prod.snd = (P : Measure X))
    (hprob : IsProbabilityMeasure ρ')
    (hbase : ρ'.map Prod.fst = 𝔓)
    (hinv : ∀ t : ℝ≥0, 0 < t → ρ'.map (D.skewProduct t) = ρ')
    (μ' : Ω → ProbabilityMeasure X) (hcond : is_conditional_law (𝔓 := 𝔓) ρ' μ')
    (hpast : has_past_measurable_tests B μ')
    (hstate : ρ'.map Prod.snd = (P : Measure X)) : ρ' = ρ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixE.lift_unique_of_four_conditions_provider D P hP ρ ρ' hρ hM hρP hprob hbase hinv μ' hcond hpast hstate
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.AppendixE

end
-- FROZEN_ANCHOR_SUFFIX_END
