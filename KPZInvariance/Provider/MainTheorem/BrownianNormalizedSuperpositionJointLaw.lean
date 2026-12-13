module

public import KPZInvariance.Frozen.BI.K1Setting.Setting
public import KPZInvariance.Frozen.BI.K1Setting.InitialProfile
public import KPZInvariance.Frozen.BI.K17bSlice.IsNormalizedBrownianSuperpositionProfile
public import KPZInvariance.Frozen.BI.K18aFutureIndependence.FutureNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import KPZInvariance.Provider.MainTheorem.BrownianNormalizedSuperpositionIdentDistrib
public import KPZInvariance.Noise.FutureIndependence

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

/-- The normalized continuous profile and original future noise have product law; [BI-7.5]. -/
theorem brownian_normalized_superposition_joint_law_provider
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
        (Measure.map (futureNoise S.W t) P) := by
  -- The output is independent of the original future vector by [BI-7.4].
  have hind := (brownian_normalized_superposition_measurable_indep_futureNoise_provider
    P S Z hZ lam s t hst U hU hU_profile).2
  have hfuture := measurable_futureNoise S.W S.white_noise.1 t
  -- Insert the Brownian marginal into the product law, as in [BI-7.5].
  have hlaw := brownian_normalized_superposition_identDistrib_provider
    P S Z hZ lam s t hst U hU hU_profile
  rw [hind.map_prod_eq_prod_map_map hU.aemeasurable hfuture.aemeasurable, hlaw.map_eq]

end KPZInvariance
