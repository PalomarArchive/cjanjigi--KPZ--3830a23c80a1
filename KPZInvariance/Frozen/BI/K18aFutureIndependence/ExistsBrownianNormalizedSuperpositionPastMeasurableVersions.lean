-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Noise.FutureIndependence

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

theorem exists_brownian_normalized_superposition_past_measurable_versions
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) :
    ∃ U : Ω → C(ℝ, ℝ), ∃ V : Ω → CicmSlice,
      Measurable[initialPastSigma P S.W S.B s t hst] U ∧
      Measurable[initialPastSigma P S.W S.B s t hst] V ∧
      (∀ ω : Ω, U ω = cicmSliceInclusion (V ω)) ∧
      ∀ᵐ ω ∂P,
        IsNormalizedBrownianSuperpositionProfile (Z ω) (S.B ω) lam s t hst (U ω) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.exists_brownian_normalized_superposition_past_measurable_versions_provider P S Z hZ lam s t hst
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
