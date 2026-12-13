-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Frozen.BI.K1Setting.Setting
public import KPZInvariance.Frozen.BI.K17bSlice.CicmSlice
public import KPZInvariance.Frozen.BI.K17bSlice.CicmSliceInclusion
public import KPZInvariance.Frozen.BI.K17bSlice.IsNormalizedBrownianSuperpositionProfile
public import KPZInvariance.Frozen.BI.K18aFutureIndependence.FutureNoise
public import KPZInvariance.Frozen.BI.K18MainTheorem.TimeTranslateNoiseTest
public import KPZInvariance.Frozen.BI.K17bSlice.InstBorelSpaceCicmSlice
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Group.Prod
public import KPZInvariance.Provider.MainTheorem.BrownianInvariantCicmSliceJointTimeTranslateLaw

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

theorem brownian_invariant_cicmSlice_joint_timeTranslate_law
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (lam s t u : ℝ) (hst : s < t) (U U' : Ω → CicmSlice)
    (hU : Measurable U) (hU' : Measurable U')
    (hU_profile : ∀ᵐ ω ∂P,
      IsNormalizedBrownianSuperpositionProfile (Z ω) (S.B ω) lam s t hst
        (cicmSliceInclusion (U ω)))
    (hU'_profile : ∀ᵐ ω ∂P,
      IsNormalizedBrownianSuperpositionProfile (Z ω) (S.B ω) lam
        (s + u) (t + u) (by linarith only [hst]) (cicmSliceInclusion (U' ω))) :
    IdentDistrib
      (fun ω => (U' ω,
        fun h : ↥(GreensCDRP.timeBandL2 (t : EReal) ⊤ (EReal.coe_lt_top t)) =>
          S.W (timeTranslateNoiseTest u h.1) ω))
      (fun ω => (U ω, futureNoise S.W t ω)) P P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.brownian_invariant_cicmSlice_joint_timeTranslate_law_provider P S Z hZ lam s t u hst U U' hU hU' hU_profile hU'_profile
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
