module

public import KPZInvariance.Frozen.BI.K1Setting.Setting
public import KPZInvariance.Frozen.BI.K1Setting.InitialProfile
public import KPZInvariance.Frozen.BI.K17bSlice.CicmSlice
public import KPZInvariance.Frozen.BI.K17bSlice.CicmSliceInclusion
public import KPZInvariance.Frozen.BI.K17bSlice.IsNormalizedBrownianSuperpositionProfile
public import KPZInvariance.Frozen.BI.K17bSlice.InstBorelSpaceCicmSlice
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import KPZInvariance.Provider.MainTheorem.BrownianNormalizedSuperpositionIdentDistrib
public import KPZInvariance.StateSpace.Slice

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

/-- The normalized output and Brownian input have equal laws in the specified CICM slice; [BI-7.3]. -/
theorem brownian_normalized_superposition_cicmSlice_identDistrib_provider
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
    IdentDistrib U F P P := by
  -- Compare compact-open marginals through the specified inclusion.
  have he := measurableEmbedding_cicmSliceInclusion_provider
  have hlaw := brownian_normalized_superposition_identDistrib_provider
    P S Z hZ lam s t hst
    (cicmSliceInclusion ∘ U) (he.measurable.comp hU) hU_profile
  have hinput : IdentDistrib (cicmSliceInclusion ∘ F)
      (fun ω => initialProfile (S.B ω) lam) P P :=
    IdentDistrib.of_ae_eq (he.measurable.comp hF).aemeasurable hF_profile
  -- Injectivity of pushforward along the Borel embedding recovers the slice law.
  refine ⟨hU.aemeasurable, hF.aemeasurable, he.map_injective ?_⟩
  rw [Measure.map_map he.measurable hU, Measure.map_map he.measurable hF]
  exact (hlaw.trans hinput.symm).map_eq

end KPZInvariance
