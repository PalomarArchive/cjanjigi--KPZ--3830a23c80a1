-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Frozen.BI.K1Setting.Setting
public import KPZInvariance.Frozen.BI.K1Setting.InitialProfile
public import KPZInvariance.Frozen.BI.K17bSlice.IsNormalizedBrownianSuperpositionProfile
public import KPZInvariance.Frozen.BI.K18MainTheorem.PositiveProfile
public import KPZInvariance.Frozen.BI.K18MainTheorem.DriftReanchor
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Group.Prod
public import KPZInvariance.Provider.MainTheorem.ExistsBrownianDriftShearLaw

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

theorem exists_brownian_drift_shear_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) :
    ∃ U₀ U : Ω → PositiveProfile, Measurable U₀ ∧ Measurable U ∧
      (∀ᵐ ω ∂P,
        IsNormalizedBrownianSuperpositionProfile (Z ω) (S.B ω) 0 s t hst (U₀ ω).1 ∧
        IsNormalizedBrownianSuperpositionProfile (Z ω) (S.B ω) lam s t hst (U ω).1) ∧
      IdentDistrib (fun ω => (U ω).1)
        (fun ω => driftReanchor lam (t - s) (U₀ ω)) P P ∧
      IdentDistrib (fun ω => driftReanchor lam (t - s) (U₀ ω))
        (fun ω => initialProfile (S.B ω) lam) P P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.exists_brownian_drift_shear_law_provider P S Z hZ lam s t hst
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
