module

public import KPZInvariance.Frozen.BI.K1Setting.Setting
public import KPZInvariance.Frozen.BI.K1Setting.InitialProfile
public import KPZInvariance.Frozen.BI.K17bSlice.CicmSlice
public import KPZInvariance.Frozen.BI.K17bSlice.CicmSliceInclusion
public import KPZInvariance.Frozen.BI.K17bSlice.IsNormalizedBrownianSuperpositionProfile
public import KPZInvariance.Frozen.BI.K18aFutureIndependence.FutureNoise
public import KPZInvariance.Frozen.BI.K17bSlice.InstBorelSpaceCicmSlice
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import KPZInvariance.Provider.MainTheorem.BrownianNormalizedSuperpositionJointLaw
public import KPZInvariance.Provider.MainTheorem.BrownianNormalizedSuperpositionCicmSliceJointLaw

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

/-- Measurable input and output slice versions satisfy Brownian invariance and both future noise product laws; [BI-7.3], [BI-7.5]. -/
theorem exists_brownian_invariant_joint_versions_provider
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
          (Measure.map (futureNoise S.W t) P) := by
  -- Keep the versions and their common defining event from [BI-7.3].
  obtain ⟨F, U, hF, hU, hprofiles⟩ :=
    exists_brownian_cicmSlice_versions_provider P S Z hZ lam s t hst
  have hF_profile := hprofiles.mono (fun _ h => h.1)
  have hU_profile := hprofiles.mono (fun _ h => h.2)
  -- Apply the marginal and both product laws to these same versions; [BI-7.5].
  refine ⟨F, U, hF, hU, hprofiles,
    brownian_normalized_superposition_cicmSlice_identDistrib_provider
      P S Z hZ lam s t hst F U hF hU hF_profile hU_profile,
    brownian_normalized_superposition_cicmSlice_joint_law_provider
      P S Z hZ lam s t hst F U hF hU hF_profile hU_profile, ?_⟩
  exact brownian_normalized_superposition_joint_law_provider
    P S Z hZ lam s t hst (cicmSliceInclusion ∘ U)
    (measurableEmbedding_cicmSliceInclusion_provider.measurable.comp hU) hU_profile

end KPZInvariance
