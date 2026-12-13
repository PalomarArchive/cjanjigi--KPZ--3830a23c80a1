-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Noise.FutureIndependence

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

theorem indep_initialPastSigma_noiseSigma_future
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (s t : ℝ) (hst : s < t) :
    Indep (initialPastSigma P S.W S.B s t hst)
      (GreensCDRP.noiseSigma P S.W (t : EReal) ⊤ (EReal.coe_lt_top t)) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.indep_initialPastSigma_noiseSigma_future_provider P S s t hst
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
