-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Frozen.BI.K1Setting.Setting
public import KPZInvariance.Frozen.BI.K1Setting.InitialProfile
public import KPZInvariance.Frozen.BI.K17bSlice.CicmSlice
public import KPZInvariance.Frozen.BI.K17bSlice.CicmSliceInclusion
public import KPZInvariance.Frozen.BI.K17bSlice.IsNormalizedBrownianSuperpositionProfile
public import KPZInvariance.Frozen.BI.K18aFutureIndependence.FutureNoise
public import KPZInvariance.Frozen.BI.K17bSlice.InstBorelSpaceCicmSlice
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Group.Prod
public import KPZInvariance.Provider.MainTheorem.BrownianNormalizedSuperpositionCicmSliceJointLaw

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

theorem brownian_normalized_superposition_cicmSlice_joint_law
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) (F U : Ω → CicmSlice)
    (hF : Measurable F) (hU : Measurable U)
    (hF_profile : ∀ᵐ ω ∂P, cicmSliceInclusion (F ω) = initialProfile (S.B ω) lam)
    (hU_profile : ∀ᵐ ω ∂P,
      IsNormalizedBrownianSuperpositionProfile (Z ω) (S.B ω) lam s t hst
        (cicmSliceInclusion (U ω))) :
    Measure.map (fun ω => (U ω, futureNoise S.W t ω)) P =
      (Measure.map F P).prod (Measure.map (futureNoise S.W t) P) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.brownian_normalized_superposition_cicmSlice_joint_law_provider P S Z hZ lam s t hst F U hF hU hF_profile hU_profile
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
