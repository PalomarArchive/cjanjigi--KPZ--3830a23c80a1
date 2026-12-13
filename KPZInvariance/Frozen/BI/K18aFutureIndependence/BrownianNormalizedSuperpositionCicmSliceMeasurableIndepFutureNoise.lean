-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Noise.FutureIndependence

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

theorem brownian_normalized_superposition_cicmSlice_measurable_indep_futureNoise
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) (U : Ω → CicmSlice)
    (hU : Measurable U)
    (hU_profile : ∀ᵐ ω ∂P,
      IsNormalizedBrownianSuperpositionProfile (Z ω) (S.B ω) lam s t hst
        (cicmSliceInclusion (U ω))) :
    Measurable[initialPastSigma P S.W S.B s t hst] U ∧
      IndepFun U (futureNoise S.W t) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.brownian_normalized_superposition_cicmSlice_measurable_indep_futureNoise_provider P S Z hZ lam s t hst U hU hU_profile
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
