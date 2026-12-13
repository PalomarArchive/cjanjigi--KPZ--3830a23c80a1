-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Noise.FutureIndependence

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

theorem noiseSigma_future_eq_comap_sup_nullSigmaAlgebra
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : GreensCDRP.SpaceTimeNoise Ω) (t : ℝ) :
    GreensCDRP.noiseSigma P W (t : EReal) ⊤ (EReal.coe_lt_top t) =
      MeasurableSpace.comap (futureNoise W t) MeasurableSpace.pi ⊔
        GreensCDRP.nullSigmaAlgebra P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.noiseSigma_future_eq_comap_sup_nullSigmaAlgebra_provider P W t
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
