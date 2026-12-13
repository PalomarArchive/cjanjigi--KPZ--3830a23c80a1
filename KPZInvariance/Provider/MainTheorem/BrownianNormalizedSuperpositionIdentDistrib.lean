module

public import KPZInvariance.Frozen.BI.K1Setting.Setting
public import KPZInvariance.Frozen.BI.K1Setting.InitialProfile
public import KPZInvariance.Frozen.BI.K17bSlice.IsNormalizedBrownianSuperpositionProfile
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import KPZInvariance.Provider.MainTheorem.ExistsBrownianDriftShearLaw
public import KPZInvariance.Invariance.MainPrep.ProfileAdapters

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

/-- Every measurable normalized output has the Brownian exponential profile law; [BI-7.2]. -/
theorem brownian_normalized_superposition_identDistrib_provider
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) (U : Ω → C(ℝ, ℝ))
    (hU : Measurable U)
    (hU_profile : ∀ᵐ ω ∂P,
      IsNormalizedBrownianSuperpositionProfile (Z ω) (S.B ω) lam s t hst (U ω)) :
    IdentDistrib U (fun ω => initialProfile (S.B ω) lam) P P := by
  -- The shear construction gives a version and its two consecutive laws.
  obtain ⟨_, V, _, _, hprofile, hshear, hinput⟩ :=
    exists_brownian_drift_shear_law_provider P S Z hZ lam s t hst
  -- Uniqueness identifies the supplied version on the common defining event.
  have he : U =ᵐ[P] fun ω => (V ω).1 := by
    filter_upwards [hU_profile, hprofile] with ω hu hv
    exact normalizedBrownianSuperpositionProfile_unique _ _ _ _ _ hst _ _ hu hv.2
  exact (IdentDistrib.of_ae_eq hU.aemeasurable he).trans (hshear.trans hinput)

end KPZInvariance
