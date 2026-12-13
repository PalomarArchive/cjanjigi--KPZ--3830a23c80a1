-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Markov.ClosedSetHit

@[expose] public section

open MeasureTheory Set
open scoped Classical NNReal

namespace PathLaws

theorem measurableSet_hit_of_continuous {Ω : Type*} {E : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → E) (S : Set E) (v : ℝ≥0)
    (hS : IsClosed S)
    (hX : HasContinuousPaths X)
    (hAdapted : Adapted ℱ X) :
    MeasurableSet[ℱ v] (hitBy X S v) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.measurableSet_hit_of_continuous_provider ℱ X S v hS hX hAdapted
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
