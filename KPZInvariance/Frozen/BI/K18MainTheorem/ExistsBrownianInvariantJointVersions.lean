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
public import KPZInvariance.Provider.MainTheorem.ExistsBrownianInvariantJointVersions

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

theorem exists_brownian_invariant_joint_versions
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) :
    ∃ F U : Ω → CicmSlice, Measurable F ∧ Measurable U ∧
      (∀ᵐ ω ∂P,
        cicmSliceInclusion (F ω) = initialProfile (S.B ω) lam ∧
        IsNormalizedBrownianSuperpositionProfile (Z ω) (S.B ω) lam s t hst
          (cicmSliceInclusion (U ω))) ∧
      IdentDistrib U F P P ∧
      Measure.map (fun ω => (U ω, futureNoise S.W t ω)) P =
        (Measure.map F P).prod (Measure.map (futureNoise S.W t) P) ∧
      Measure.map (fun ω => (cicmSliceInclusion (U ω), futureNoise S.W t ω)) P =
        (Measure.map (fun ω => initialProfile (S.B ω) lam) P).prod
          (Measure.map (futureNoise S.W t) P) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.exists_brownian_invariant_joint_versions_provider P S Z hZ lam s t hst
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
