module

public import KPZInvariance.Frozen.BI.K1Setting.Setting
public import KPZInvariance.Frozen.BI.K17bSlice.IsNormalizedBrownianSuperpositionProfile
public import KPZInvariance.Frozen.BI.K18aFutureIndependence.FutureNoise
public import KPZInvariance.Frozen.BI.K18MainTheorem.TimeTranslateNoiseTest
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import KPZInvariance.Invariance.DriftBridge.TimeTranslateIntegralLaw
public import KPZInvariance.Provider.MainTheorem.FutureNoiseTimeTranslateLaw

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

/-- Translating both times preserves the joint law of the continuous profile and reindexed future noise; [BI-7.5]. -/
theorem brownian_invariant_joint_timeTranslate_law_provider
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (lam s t u : ℝ) (hst : s < t) (U U' : Ω → C(ℝ, ℝ))
    (hU : Measurable U) (hU' : Measurable U')
    (hU_profile : ∀ᵐ ω ∂P,
      IsNormalizedBrownianSuperpositionProfile (Z ω) (S.B ω) lam s t hst (U ω))
    (hU'_profile : ∀ᵐ ω ∂P,
      IsNormalizedBrownianSuperpositionProfile (Z ω) (S.B ω) lam
        (s + u) (t + u) (by linarith only [hst]) (U' ω)) :
    IdentDistrib
      (fun ω => (U' ω,
        fun h : ↥(GreensCDRP.timeBandL2 (t : EReal) ⊤ (EReal.coe_lt_top t)) =>
          S.W (timeTranslateNoiseTest u h.1) ω))
      (fun ω => (U ω, futureNoise S.W t ω)) P P := by
  -- The integrated Green shift law supplies the profile marginal.
  have hprofile := normalized_superposition_timeTranslate_identDistrib
    P S Z hZ lam s t u hst U U' hU hU' hU_profile hU'_profile
  -- Translating the test carrier supplies the future marginal.
  obtain ⟨e, he, hfuture⟩ := futureNoise_timeTranslate_law_provider P S t u
  have hnoise : IdentDistrib
      (fun ω => fun h : ↥(GreensCDRP.timeBandL2 (t : EReal) ⊤ (EReal.coe_lt_top t)) =>
        S.W (timeTranslateNoiseTest u h.1) ω)
      (futureNoise S.W t) P P := by
    simpa only [futureNoise, he] using hfuture
  -- K18A gives independence at each pair of times, preserved by reindexing.
  have hind := (brownian_normalized_superposition_measurable_indep_futureNoise_provider
    P S Z hZ lam s t hst U hU hU_profile).2
  have hind' := (brownian_normalized_superposition_measurable_indep_futureNoise_provider
    P S Z hZ lam (s + u) (t + u) (by linarith only [hst]) U' hU' hU'_profile).2
  have hreindex : Measurable
      (fun f : ↥(GreensCDRP.timeBandL2 ((t + u : ℝ) : EReal) ⊤
          (EReal.coe_lt_top (t + u))) → ℝ => fun h => f (e h)) :=
    measurable_pi_iff.mpr (fun h => measurable_pi_apply (e h))
  have hind_reindexed : IndepFun U'
      (fun ω => fun h : ↥(GreensCDRP.timeBandL2 (t : EReal) ⊤ (EReal.coe_lt_top t)) =>
        S.W (timeTranslateNoiseTest u h.1) ω) P := by
    simpa only [Function.comp_def, id_eq, futureNoise, he] using
      hind'.comp measurable_id hreindex
  exact hprofile.prodMk hnoise hind_reindexed hind

end KPZInvariance
