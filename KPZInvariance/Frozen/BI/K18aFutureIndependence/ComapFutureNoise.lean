-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Noise.FutureIndependence

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

theorem comap_futureNoise {Ω : Type*} (W : GreensCDRP.SpaceTimeNoise Ω) (t : ℝ) :
    MeasurableSpace.comap (futureNoise W t) MeasurableSpace.pi =
      ⨆ h ∈ GreensCDRP.timeBandL2 (t : EReal) ⊤ (EReal.coe_lt_top t),
        MeasurableSpace.comap (W h) inferInstance :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.comap_futureNoise_provider W t
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
