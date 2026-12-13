-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Noise.FutureIndependence

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

theorem measurable_noiseSigma_futureNoise {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : GreensCDRP.SpaceTimeNoise Ω) (t : ℝ) :
    Measurable[GreensCDRP.noiseSigma P W (t : EReal) ⊤ (EReal.coe_lt_top t)]
      (futureNoise W t) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.measurable_noiseSigma_futureNoise_provider P W t
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
