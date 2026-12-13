-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Markov.ClosedSetHit
public import PathLaws.Frozen.BI.P3ClosedSetHit.IsStoppingTimeHittingBtwnOfContinuous

@[expose] public section

open MeasureTheory Set
open scoped Classical NNReal

namespace PathLaws

theorem measurableSet_hit_hittingBtwn_of_continuous {Ω : Type*} {E : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → E) (S : Set E) (T : ℝ≥0)
    (hS : IsClosed S)
    (hX : HasContinuousPaths X)
    (hAdapted : Adapted ℱ X) :
    MeasurableSet[
      (isStoppingTime_hittingBtwn_of_continuous
        ℱ X S T hS hX hAdapted).measurableSpace]
      (hitBy X S T) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.measurableSet_hit_hittingBtwn_of_continuous_provider ℱ X S T hS hX hAdapted
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
