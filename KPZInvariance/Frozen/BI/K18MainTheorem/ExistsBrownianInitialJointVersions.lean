-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Frozen.BI.K1Setting.Setting
public import KPZInvariance.Frozen.BI.K1Setting.InitialProfile
public import KPZInvariance.Frozen.BI.K17bSlice.CicmSlice
public import KPZInvariance.Frozen.BI.K17bSlice.CicmSliceInclusion
public import KPZInvariance.Frozen.BI.K18aFutureIndependence.FutureNoise
public import KPZInvariance.Frozen.BI.K17bSlice.InstBorelSpaceCicmSlice
public import Mathlib.MeasureTheory.Group.Prod
public import KPZInvariance.Provider.MainTheorem.ExistsBrownianInitialJointVersions

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

theorem exists_brownian_initial_joint_versions
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (lam t : ℝ) :
    ∃ F : Ω → CicmSlice, Measurable F ∧
      (∀ᵐ ω ∂P, cicmSliceInclusion (F ω) = initialProfile (S.B ω) lam) ∧
      Measure.map (fun ω => (F ω, futureNoise S.W t ω)) P =
        (Measure.map F P).prod (Measure.map (futureNoise S.W t) P) ∧
      Measure.map (fun ω => (initialProfile (S.B ω) lam, futureNoise S.W t ω)) P =
        (Measure.map (fun ω => initialProfile (S.B ω) lam) P).prod
          (Measure.map (futureNoise S.W t) P) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.exists_brownian_initial_joint_versions_provider P S lam t
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
