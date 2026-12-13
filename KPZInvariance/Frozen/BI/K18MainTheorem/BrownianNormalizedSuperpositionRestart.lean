-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Frozen.BI.K1Setting.Setting
public import KPZInvariance.Frozen.BI.K17bSlice.CicmSlice
public import KPZInvariance.Frozen.BI.K17bSlice.CicmSliceInclusion
public import KPZInvariance.Frozen.BI.K17bSlice.IsBrownianSuperpositionProfile
public import KPZInvariance.Frozen.BI.K17bSlice.IsNormalizedBrownianSuperpositionProfile
public import KPZInvariance.Frozen.BI.K18MainTheorem.IsSliceSuperpositionProfile
public import KPZInvariance.Frozen.BI.K18MainTheorem.IsNormalizedSliceSuperpositionProfile
public import KPZInvariance.Frozen.BI.K17bSlice.InstBorelSpaceCicmSlice
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Group.Prod
public import KPZInvariance.Provider.MainTheorem.BrownianNormalizedSuperpositionRestart

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

theorem brownian_normalized_superposition_restart
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) (U : Ω → CicmSlice)
    (hU_profile : ∀ᵐ ω ∂P,
      IsNormalizedBrownianSuperpositionProfile (Z ω) (S.B ω) lam s t hst
        (cicmSliceInclusion (U ω))) :
    ∀ᵐ ω ∂P, ∃ Vt : C(ℝ, ℝ),
      IsBrownianSuperpositionProfile (Z ω) (S.B ω) lam s t hst Vt ∧
      ∀ (r : ℝ) (htr : t < r), ∃ V R : C(ℝ, ℝ),
        IsBrownianSuperpositionProfile (Z ω) (S.B ω) lam s r (hst.trans htr) V ∧
        IsSliceSuperpositionProfile (Z ω) (U ω) t r htr R ∧
        (∀ x : ℝ, R x = V x / Vt 0) ∧
        IsNormalizedSliceSuperpositionProfile (Z ω) (U ω) t r htr
          (fun x => V x / V 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.brownian_normalized_superposition_restart_provider P S Z hZ lam s t hst U hU_profile
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
