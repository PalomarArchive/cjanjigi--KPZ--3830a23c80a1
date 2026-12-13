module

public import KPZInvariance.Frozen.BI.K1Setting.Setting
public import KPZInvariance.Frozen.BI.K17bSlice.CicmSlice
public import KPZInvariance.Frozen.BI.K17bSlice.CicmSliceInclusion
public import KPZInvariance.Frozen.BI.K17bSlice.IsNormalizedBrownianSuperpositionProfile
public import KPZInvariance.Frozen.BI.K18aFutureIndependence.FutureNoise
public import KPZInvariance.Frozen.BI.K18MainTheorem.TimeTranslateNoiseTest
public import KPZInvariance.Frozen.BI.K17bSlice.InstBorelSpaceCicmSlice
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import KPZInvariance.Provider.MainTheorem.BrownianInvariantJointTimeTranslateLaw
public import Mathlib.MeasureTheory.MeasurableSpace.Prod

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

/-- Translating both times preserves the joint law of the CICM slice and reindexed future noise; [BI-7.5]. -/
theorem brownian_invariant_cicmSlice_joint_timeTranslate_law_provider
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
      (fun ω => (U ω, futureNoise S.W t ω)) P P := by
  -- Apply the compact-open law to both inclusions.
  have hi := measurableEmbedding_cicmSliceInclusion_provider
  have hlaw := brownian_invariant_joint_timeTranslate_law_provider P S Z hZ lam s t u hst
    (cicmSliceInclusion ∘ U) (cicmSliceInclusion ∘ U')
    (hi.measurable.comp hU) (hi.measurable.comp hU') hU_profile hU'_profile
  have hfuture : Measurable (futureNoise S.W t) :=
    measurable_futureNoise S.W S.white_noise.1 t
  have hfuture' : Measurable
      (fun ω => fun h : ↥(GreensCDRP.timeBandL2 (t : EReal) ⊤ (EReal.coe_lt_top t)) =>
        S.W (timeTranslateNoiseTest u h.1) ω) :=
    measurable_pi_iff.mpr (fun h => S.white_noise.1 _)
  -- Pull the pair measures back through the product embedding.
  refine ⟨(hU'.prodMk hfuture').aemeasurable, (hU.prodMk hfuture).aemeasurable, ?_⟩
  apply (hi.prodMap (MeasurableEmbedding.id (α :=
    ↥(GreensCDRP.timeBandL2 (t : EReal) ⊤ (EReal.coe_lt_top t)) → ℝ))).map_injective
  rw [Measure.map_map (hi.measurable.prodMap measurable_id) (hU'.prodMk hfuture'),
    Measure.map_map (hi.measurable.prodMap measurable_id) (hU.prodMk hfuture)]
  exact hlaw.map_eq

end KPZInvariance
