-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Frozen.BI.K1Setting.Setting
public import KPZInvariance.Frozen.BI.K1Setting.InitialProfile
public import KPZInvariance.Frozen.BI.K17bSlice.IsNormalizedBrownianSuperpositionProfile
public import KPZInvariance.Frozen.BI.K18aFutureIndependence.FutureNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Group.Prod
public import KPZInvariance.Provider.MainTheorem.BrownianNormalizedSuperpositionJointLaw

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

theorem brownian_normalized_superposition_joint_law
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) (U : Ω → C(ℝ, ℝ))
    (hU : Measurable U)
    (hU_profile : ∀ᵐ ω ∂P,
      IsNormalizedBrownianSuperpositionProfile (Z ω) (S.B ω) lam s t hst (U ω)) :
    Measure.map (fun ω => (U ω, futureNoise S.W t ω)) P =
      (Measure.map (fun ω => initialProfile (S.B ω) lam) P).prod
        (Measure.map (futureNoise S.W t) P) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.brownian_normalized_superposition_joint_law_provider P S Z hZ lam s t hst U hU hU_profile
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
