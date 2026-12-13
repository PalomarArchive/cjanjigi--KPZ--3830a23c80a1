module

public import KPZInvariance.Invariance.DriftBridge.DriftNormalization
public import PathLaws.Measure.FiniteEvaluationExt

/-! Spatial integration and normalization of the Green shift law, [BI-7.5]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

/-- Translating both times preserves finite evaluations of Brownian-data
superpositions. This is the spatial-integration shift argument of [BI-7.5]. -/
theorem brownian_superposition_timeTranslate_fin_eval_identDistrib
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (lam s t u : ℝ) (hst : s < t) (V V' : Ω → C(ℝ, ℝ))
    (hVm : Measurable V) (hV'm : Measurable V')
    (hV : ∀ᵐ ω ∂P,
      IsBrownianSuperpositionProfile (Z ω) (S.B ω) lam s t hst (V ω))
    (hV' : ∀ᵐ ω ∂P,
      IsBrownianSuperpositionProfile (Z ω) (S.B ω) lam
        (s + u) (t + u) (by linarith only [hst]) (V' ω))
    (n : ℕ) (x : Fin n → ℝ) :
    IdentDistrib (fun ω i => V' ω (x i)) (fun ω i => V ω (x i)) P P := by
  have hstu : s + u < t + u := by linarith only [hst]
  have hBm : Measurable S.B := aemeasurable_iff_measurable.mp
    S.brownian.aemeasurable_and_zero_provider.1
  let f (ω : Ω) (y : ℝ) (i : Fin n) : ℝ :=
    GreensCDRP.greenFunction (Z ω) 1 (s + u) y (t + u) (x i) hstu *
      initialProfile (S.B ω) lam y
  let g (ω : Ω) (y : ℝ) (i : Fin n) : ℝ :=
    GreensCDRP.greenFunction (Z ω) 1 s y t (x i) hst * initialProfile (S.B ω) lam y
  have hcontinuous (a b : ℝ) (hab : a < b) (ω : Ω) (i : Fin n) :
      Continuous (fun y => GreensCDRP.greenFunction (Z ω) 1 a y b (x i) hab *
        initialProfile (S.B ω) lam y) := by
    have hz := (GreensCDRP.continuous_greenFunction_strict_parameters (Z ω)).comp
      (show Continuous (fun y : ℝ =>
        (⟨(1, a, y, b, x i), hab⟩ :
          {p : ℝ × ℝ × ℝ × ℝ × ℝ // p.2.1 < p.2.2.2.1})) from
        Continuous.subtype_mk (by fun_prop) _)
    exact hz.mul (initialProfile (S.B ω) lam).continuous
  have hmeasurable (a b : ℝ) (hab : a < b) (y : ℝ) (i : Fin n) :
      Measurable (fun ω => GreensCDRP.greenFunction (Z ω) 1 a y b (x i) hab *
        initialProfile (S.B ω) lam y) := by
    exact (((ContinuousMap.measurable_eval _).comp hZ.1).const_mul _).mul
      ((((ContinuousMap.measurable_eval y).comp hBm).add measurable_const).exp)
  -- The initial Brownian path is independent of both finite Green vectors.
  have hfinite (k : ℕ) (y : Fin k → ℝ) :
      IdentDistrib (fun ω j i => f ω (y j) i) (fun ω j i => g ω (y j) i) P P := by
    let a (l : Fin (k * n)) : ℝ := y (finProdFinEquiv.symm l).1
    let b (l : Fin (k * n)) : ℝ := x (finProdFinEquiv.symm l).2
    have hzlaw := green_timeTranslate_fin_eval_identDistrib P S Z hZ s t u hst (k * n) a b
    have hind' := brownian_indep_green_fin_eval P S Z hZ (s + u) (t + u) hstu (k * n) a b
    have hind := brownian_indep_green_fin_eval P S Z hZ s t hst (k * n) a b
    have hpair := (IdentDistrib.refl hBm.aemeasurable).prodMk hzlaw hind' hind
    have hmap : Measurable (fun p : C(ℝ, ℝ) × (Fin (k * n) → ℝ) =>
        fun j : Fin k => fun i : Fin n =>
          p.2 (finProdFinEquiv (j, i)) * initialProfile p.1 lam (y j)) := by
      apply measurable_pi_iff.mpr
      intro j
      apply measurable_pi_iff.mpr
      intro i
      exact ((measurable_pi_apply _).comp measurable_snd).mul
        ((((ContinuousMap.measurable_eval (y j)).comp measurable_fst).add measurable_const).exp)
    simpa only [Function.comp_def, a, b, Equiv.symm_apply_apply, f, g] using hpair.comp hmap
  -- The same bounded-mesh and whole-line limits transport the shift law.
  apply integral_fin_family_identDistrib P n f g
    (fun ω i => V' ω (x i)) (fun ω i => V ω (x i))
    (measurable_pi_iff.mpr fun i => (ContinuousMap.measurable_eval _).comp hV'm)
    (measurable_pi_iff.mpr fun i => (ContinuousMap.measurable_eval _).comp hVm)
    (hcontinuous (s + u) (t + u) hstu) (hcontinuous s t hst)
    (hmeasurable (s + u) (t + u) hstu) (hmeasurable s t hst) hfinite
  · filter_upwards [hV'] with ω hω
    exact fun i => ⟨(hω.1 (x i)).1, hω.2 (x i)⟩
  · filter_upwards [hV] with ω hω
    exact fun i => ⟨(hω.1 (x i)).1, hω.2 (x i)⟩

/-- The normalized continuous Brownian-data profile has the same law after
translating both deterministic times; [BI-7.5]. The proof integrates the
Green shift law and then uses dense continuous-path evaluation uniqueness. -/
theorem normalized_superposition_timeTranslate_identDistrib
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (lam s t u : ℝ) (hst : s < t) (U U' : Ω → C(ℝ, ℝ))
    (hUm : Measurable U) (hU'm : Measurable U')
    (hU : ∀ᵐ ω ∂P,
      IsNormalizedBrownianSuperpositionProfile (Z ω) (S.B ω) lam s t hst (U ω))
    (hU' : ∀ᵐ ω ∂P,
      IsNormalizedBrownianSuperpositionProfile (Z ω) (S.B ω) lam
        (s + u) (t + u) (by linarith only [hst]) (U' ω)) :
    IdentDistrib U' U P P := by
  have hstu : s + u < t + u := by linarith only [hst]
  obtain ⟨V, hVm, hV⟩ := exists_positive_brownian_superposition_version P S Z hZ lam s t hst
  obtain ⟨V', hV'm, hV'⟩ := exists_positive_brownian_superposition_version
    P S Z hZ lam (s + u) (t + u) hstu
  have hVcm : Measurable (fun ω => (V ω).1) := measurable_subtype_coe.comp hVm
  have hV'cm : Measurable (fun ω => (V' ω).1) := measurable_subtype_coe.comp hV'm
  -- Include zero before dividing each finite-dimensional translated law.
  have hfinite (n : ℕ) (x : Fin n → ℝ) :
      IdentDistrib (fun ω i => U' ω (x i)) (fun ω i => U ω (x i)) P P := by
    have hlaw := brownian_superposition_timeTranslate_fin_eval_identDistrib P S Z hZ
      lam s t u hst (fun ω => (V ω).1) (fun ω => (V' ω).1)
      hVcm hV'cm hV hV' (n + 1) (Fin.cons 0 x)
    have hnorm := hlaw.comp
      (measurable_pi_iff.mpr fun i : Fin n =>
        (measurable_pi_apply i.succ).div (measurable_pi_apply 0))
    have hleft : IdentDistrib (fun ω i => U' ω (x i))
        (fun ω i => (V' ω).1 (x i) / (V' ω).1 0) P P := by
      apply IdentDistrib.of_ae_eq
        (measurable_pi_iff.mpr fun i => (ContinuousMap.measurable_eval _).comp hU'm).aemeasurable
      filter_upwards [hU', hV'] with ω hu hv
      funext i
      exact normalized_superposition_eq_ratio _ _ _ _ _ hstu _ _ hu hv (x i)
    have hright : IdentDistrib (fun ω i => U ω (x i))
        (fun ω i => (V ω).1 (x i) / (V ω).1 0) P P := by
      apply IdentDistrib.of_ae_eq
        (measurable_pi_iff.mpr fun i => (ContinuousMap.measurable_eval _).comp hUm).aemeasurable
      filter_upwards [hU, hV] with ω hu hv
      funext i
      exact normalized_superposition_eq_ratio _ _ _ _ _ hst _ _ hu hv (x i)
    have hnorm' : IdentDistrib
        (fun ω i => (V' ω).1 (x i) / (V' ω).1 0)
        (fun ω i => (V ω).1 (x i) / (V ω).1 0) P P := by
      simpa only [Function.comp_def, Pi.div_apply, Fin.cons_succ, Fin.cons_zero] using hnorm
    exact hleft.trans (hnorm'.trans hright.symm)
  -- The common finite-evaluation API identifies the continuous-path laws.
  exact PathLaws.identDistrib_continuous_of_fin_eval hU'm.aemeasurable hUm.aemeasurable hfinite

end KPZInvariance
