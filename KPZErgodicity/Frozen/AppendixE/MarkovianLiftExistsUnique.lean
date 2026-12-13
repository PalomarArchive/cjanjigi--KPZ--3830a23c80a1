-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixE.CocycleIsStationary
public import KPZErgodicity.Frozen.AppendixE.CocycleIsInvariant
public import KPZErgodicity.Frozen.AppendixE.IsMarkovian

import KPZErgodicity.AppendixE.Provider.MarkovianLiftExistsUnique

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- `1to1`: a stationary state law has exactly one Markovian invariant lift with that marginal. -/
theorem markovian_lift_exists_unique
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] [PolishSpace X] [Nonempty X]
    {𝔓 : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure 𝔓]
    {B : KPZErgodicity.AppendixE.WhiteNoiseBase 𝔓} (D : Cocycle (X := X) B)
    (P : ProbabilityMeasure X) (hP : D.is_stationary P) :
    ∃! ρ : Measure (Ω × X),
      D.is_invariant ρ ∧ is_markovian B ρ ∧ ρ.map Prod.snd = (P : Measure X) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixE.markovian_lift_exists_unique_provider D P hP
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.AppendixE

end
-- FROZEN_ANCHOR_SUFFIX_END
