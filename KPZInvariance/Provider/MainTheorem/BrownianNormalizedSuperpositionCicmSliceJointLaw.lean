module

public import KPZInvariance.Frozen.BI.K1Setting.Setting
public import KPZInvariance.Frozen.BI.K1Setting.InitialProfile
public import KPZInvariance.Frozen.BI.K17bSlice.CicmSlice
public import KPZInvariance.Frozen.BI.K17bSlice.CicmSliceInclusion
public import KPZInvariance.Frozen.BI.K17bSlice.IsNormalizedBrownianSuperpositionProfile
public import KPZInvariance.Frozen.BI.K18aFutureIndependence.FutureNoise
public import KPZInvariance.Frozen.BI.K17bSlice.InstBorelSpaceCicmSlice
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import KPZInvariance.Provider.MainTheorem.BrownianNormalizedSuperpositionCicmSliceIdentDistrib
public import KPZInvariance.Noise.FutureIndependence

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

/-- The normalized CICM slice and original future noise have product law; [BI-7.5]. -/
theorem brownian_normalized_superposition_cicmSlice_joint_law_provider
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
      (Measure.map F P).prod (Measure.map (futureNoise S.W t) P) := by
  -- Independence in [BI-7.4] also holds in the specified slice Borel structure.
  have hind :=
    (brownian_normalized_superposition_cicmSlice_measurable_indep_futureNoise_provider
      P S Z hZ lam s t hst U hU hU_profile).2
  have hfuture := measurable_futureNoise S.W S.white_noise.1 t
  -- Insert the slice marginal from [BI-7.3] into the product law of [BI-7.5].
  have hlaw := brownian_normalized_superposition_cicmSlice_identDistrib_provider
    P S Z hZ lam s t hst F U hF hU hF_profile hU_profile
  rw [hind.map_prod_eq_prod_map_map hU.aemeasurable hfuture.aemeasurable, hlaw.map_eq]

end KPZInvariance
