-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Cancellation.FirstMeetingAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem measurePreserving_meetingSwapPair (T : ℝ≥0) (ν : StandardWienerLaw)
    (x : Fin 2 → ℝ) :
    MeasurePreserving (meetingSwapPair (T := T))
      (referencePairLaw ν T x) (referencePairLaw ν T x) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.measurePreserving_meetingSwapPair_provider T ν x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
