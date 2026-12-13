module

public import KPZErgodicity.Main.Busemann.BrownianStartProofsAux
public import KPZErgodicity.Main.Green.StationaryMeanAux
public import GreensCDRP.KM.GreenConcentrationAux
public import GreensCDRP.GaussianAdapters.HeatKernel
public import GreensCDRP.WalshChaos.ChaosSumMoment
public import KPZInvariance.Mollified.Regularity.GaussianMoments
public import GreensCDRP.Chaos.Provider.CovShift
public import PathLaws.Measure.FiniteEvaluationExt
public import GreensCDRP.Analysis.HeatMeasurable

@[expose] public section

/-! # Brownian-start moments for the stationary calibration

Source labels: SHE, lm:stat and lem:mombd. Heat averaging, independence, Jensen and
the accepted Green moments give bounded-duration positive and inverse moments.
The constants depend only on power and horizon. They imply integrable and
square-integrable heights, including the initial time. Finite chaos shift
laws give time translation of spatial slices. Squared-heat-kernel estimates
give the terminal causal integrand's spatial and temporal L² bounds.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace KPZErgodicity

/-- Positive and inverse normalized Green moments are bounded uniformly in
space and bounded positive durations; `SHE`, using `lem:mombd`. The constant
depends only on the power and horizon. -/
theorem StationaryMean.normalized_green_power_window_bound
    (q T : ℝ) (hq : q < 0 ∨ 1 ≤ q) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : GreensCDRP.SpaceTimeNoise Ω) (_hW : GreensCDRP.IsWhiteNoise P W)
        (Z : GreensCDRP.NormalizedGreenField Ω)
        (_hZ : GreensCDRP.IsNormalizedGreenField P W Z)
        (t : ℝ) (ht : 0 < t) (_hT : t ≤ T) (y x : ℝ),
        Integrable (fun ω => Z ω (⟨(0, y, t, x), ht.le⟩, 1) ^ q) P ∧
        (∫ ω, Z ω (⟨(0, y, t, x), ht.le⟩, 1) ^ q ∂P) ≤ K := by
  rcases hq with hneg | hge
  · obtain ⟨C, hC, hroot⟩ :=
      GreensCDRP.isRnField_negative_root_moment_exponential (-q) (neg_pos.mpr hneg)
    refine ⟨C * Real.exp (C * T), mul_pos hC (Real.exp_pos _), ?_⟩
    intro Ω _ P _ W hW Z hZ t ht htT y x
    have hr := hroot Ω P W hW Z hZ t ht.le
    simp only [neg_neg] at hr
    -- Shift and shear reduce inverse moments to the centered root.
    have hd := (GreensCDRP.isRnField_eval_root_identDistrib
      P W hW Z hZ 0 y t x 1 ht).comp (measurable_id.pow_const q)
    simp only [sub_zero] at hd
    refine ⟨hd.symm.integrable_snd hr.1, hd.integral_eq.trans_le (hr.2.trans ?_)⟩
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left htT hC.le)) hC.le
  · have hqpos : 0 < q := zero_lt_one.trans_le hge
    obtain ⟨C, hC, hmoment⟩ := GreensCDRP.exists_chaos_sum_abs_moment_bound_uniform q hqpos
    refine ⟨C * Real.exp (C * T), mul_pos hC (Real.exp_pos _), ?_⟩
    intro Ω _ P _ W hW Z hZ t ht htT y x
    have hdata := hZ
    obtain ⟨_, I, hI, hpoint⟩ := hdata
    obtain ⟨V, hV, hZV⟩ := (hpoint 0 y t x 1 ht.le).1 ht
    have hb := hmoment Ω P W hW I hI 0 y t x 1 V ht.le hV
    simp only [one_pow, mul_one, sub_zero] at hb
    have hpos := (GreensCDRP.isRnField_ae_positive Ω P W hW Z hZ).mono
      (fun _ h => h 0 y t x 1 ht.le)
    have hnonneg : ∀ᵐ ω ∂P, 0 ≤ Z ω (⟨(0, y, t, x), ht.le⟩, 1) ^ q :=
      hpos.mono fun _ h => Real.rpow_nonneg h.le _
    -- Convert the accepted absolute-chaos bound to the actual positive field.
    have hpw : (∫⁻ ω, ENNReal.ofReal (Z ω (⟨(0, y, t, x), ht.le⟩, 1) ^ q) ∂P) ≤
        ENNReal.ofReal (C * Real.exp (C * t)) := by
      convert hb using 1
      apply lintegral_congr_ae
      filter_upwards [hZV, hpos] with ω he hp
      rw [he] at hp ⊢
      rw [abs_of_pos hp, ENNReal.ofReal_rpow_of_pos hp]
    have hm : Measurable (fun ω => Z ω (⟨(0, y, t, x), ht.le⟩, 1) ^ q) :=
      ((ContinuousMap.measurable_eval _).comp hZ.1).pow_const q
    have hi : Integrable (fun ω => Z ω (⟨(0, y, t, x), ht.le⟩, 1) ^ q) P :=
      ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnonneg).mpr
        (hpw.trans_lt ENNReal.ofReal_lt_top)⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hi hnonneg] at hpw
    have hr := (ENNReal.ofReal_le_ofReal_iff (mul_pos hC (Real.exp_pos _)).le).mp hpw
    refine ⟨hi, hr.trans ?_⟩
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left htT hC.le)) hC.le

/-- The Gaussian heat law and the physical heat-weighted spatial integral
have identical integrability conditions; `SHE`, the heat-average step. -/
theorem StationaryMean.integrable_gaussian_iff_heat
    (t : ℝ) (ht : 0 < t) (x : ℝ) (f : ℝ → ℝ) :
    Integrable f (gaussianReal x (NNReal.mk t ht.le)) ↔
      Integrable (fun y => GreensCDRP.heat t (x - y) * f y) := by
  have hne : NNReal.mk t ht.le ≠ 0 := fun h => ht.ne' (congrArg NNReal.toReal h)
  have hheat (y : ℝ) : GreensCDRP.heat t (x - y) = gaussianPDFReal x (NNReal.mk t ht.le) y := by
    rw [GreensCDRP.HeatKernel.heat_eq_of_pos ht]
    unfold gaussianPDFReal
    simp only [NNReal.coe_mk]
    rw [show (x - y) ^ 2 = (y - x) ^ 2 by ring, neg_div]
  rw [gaussianReal_of_var_ne_zero x hne]
  simpa only [toReal_gaussianPDF, smul_eq_mul, ← hheat] using
    (integrable_withDensity_iff_integrable_smul' (μ := (volume : Measure ℝ))
      (measurable_gaussianPDF x (NNReal.mk t ht.le))
      (ae_of_all _ fun _ => gaussianPDF_lt_top) (g := f))

/-- The physical heat average is expectation under the Gaussian heat law;
`SHE`, the heat-average step. -/
theorem StationaryMean.integral_gaussian_eq_heat
    (t : ℝ) (ht : 0 < t) (x : ℝ) (f : ℝ → ℝ) :
    Integrable f (gaussianReal x (NNReal.mk t ht.le)) →
      (∫ y, f y ∂gaussianReal x (NNReal.mk t ht.le)) =
        ∫ y, GreensCDRP.heat t (x - y) * f y := by
  intro _
  have hne : NNReal.mk t ht.le ≠ 0 := fun h => ht.ne' (congrArg NNReal.toReal h)
  rw [integral_gaussianReal_eq_integral_smul hne]
  congr 1
  funext y
  rw [smul_eq_mul, GreensCDRP.HeatKernel.heat_eq_of_pos ht]
  unfold gaussianPDFReal
  simp only [NNReal.coe_mk]
  rw [show (x - y) ^ 2 = (y - x) ^ 2 by ring, neg_div]

/-- A measurable positive solution has measurable height readouts, including
its initial time; `SHE`, stationary calibration. -/
theorem measurable_brownian_start_log_value
    {Ω : Type*} [MeasurableSpace Ω]
    (U : Ω → BrownianStartSolution) (hU : Measurable U)
    (S t : ℝ) (hst : S ≤ t) (x : ℝ) :
    Measurable (fun p => Real.log (brownianStartValue S (U p) t hst x)) := by
  -- Evaluation on the continuous-path carrier precedes the logarithm.
  exact ((ContinuousMap.measurable_eval _).comp
    (measurable_subtype_coe.comp hU)).log


/-- Positive and inverse moments of the independent Brownian start are
uniform on bounded durations, with the Brownian spatial exponential envelope;
`SHE`, stationary calibration. The constant depends only on power and horizon. -/
theorem stationary_brownian_start_power_window_bound
    (q T : ℝ) (hq : q < 0 ∨ 1 ≤ q) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : GreensCDRP.SpaceTimeNoise Ω) (_hW : GreensCDRP.IsWhiteNoise P W)
        (Z : GreensCDRP.NormalizedGreenField Ω)
        (_hZ : GreensCDRP.IsNormalizedGreenField P W Z)
        (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
        (_hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
        (U : BrownianStartSample Ω → BrownianStartSolution) (_hUm : Measurable U)
        (_hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
        (t : Set.Ici (0 : ℝ)) (_hT : (t : ℝ) ≤ T) (x : ℝ),
        Integrable (fun p => brownianStartValue 0 (U p) t t.2 x ^ q) (P.prod BM) ∧
        (∫ p, brownianStartValue 0 (U p) t t.2 x ^ q ∂P.prod BM) ≤
          K * Real.exp (q ^ 2 * |x| / 2) := by
  obtain ⟨C, hC, hgreen⟩ := StationaryMean.normalized_green_power_window_bound q T hq
  let K := max 1 (C * (2 * Real.exp (T * (q ^ 2 / 2) ^ 2 / 2)))
  refine ⟨K, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro Ω _ P _ W hW Z hZ BM _ hBM U hUm hU t htT x
  have hb := (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider
    BM (fun B => B)).mpr hBM
  have hpos := (GreensCDRP.isRnField_ae_positive Ω P W hW Z hZ)
  have hbm (y : ℝ) := hb.integrable_exp_mul_eval_provider q y
  rcases eq_or_lt_of_le t.2 with ht0 | ht
  · -- At duration zero the formula is the ordinary Brownian exponential moment.
    have heq : (fun p => brownianStartValue 0 (U p) t t.2 x ^ q) =ᵐ[P.prod BM]
        (fun p => Real.exp (q * p.2 x)) := by
      filter_upwards [hU] with p hp
      have hv : brownianStartValue 0 (U p) t t.2 x = Real.exp (p.2 x) := by
        have hzero : t = (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) := Subtype.ext ht0.symm
        subst t
        simp only [brownianStartValue, sub_self]
        rw [hp.1 x]
        change Real.exp (p.2 x + 0 * x) = Real.exp (p.2 x)
        rw [zero_mul, add_zero]
      rw [hv, ← Real.exp_mul, mul_comm]
    refine ⟨((hbm x).1.comp_snd P).congr heq.symm, ?_⟩
    have hprodmean : (∫ p : BrownianStartSample Ω, Real.exp (q * p.2 x) ∂P.prod BM) =
        ∫ B, Real.exp (q * B x) ∂BM := by
      simpa only [probReal_univ, one_smul] using
        (integral_fun_snd (μ := P) (ν := BM) (fun B : C(ℝ, ℝ) => Real.exp (q * B x)))
    rw [integral_congr_ae heq, hprodmean, (hbm x).2]
    exact le_mul_of_one_le_left (Real.exp_nonneg _) (le_max_left _ _)
  · let μ := P.prod BM
    let ν := gaussianReal x (NNReal.mk t ht.le)
    let F : BrownianStartSample Ω × ℝ → ℝ := fun v =>
      Z v.1.1 (⟨(0, v.2, t, x), ht.le⟩, 1) * Real.exp (v.1.2 v.2)
    let : LocallyCompactSpace ↥GreensCDRP.timeOrderedQuadruples :=
      (show IsClosed GreensCDRP.timeOrderedQuadruples from isClosed_le continuous_fst
        (continuous_fst.comp (continuous_snd.comp continuous_snd))).locallyCompactSpace
    have hFm : Measurable F := by
      have hz : Measurable (fun v : BrownianStartSample Ω × ℝ =>
          Z v.1.1 (⟨(0, v.2, t, x), ht.le⟩, 1)) :=
        continuous_eval.measurable.comp
          ((hZ.1.comp (measurable_fst.comp measurable_fst)).prodMk (by fun_prop))
      exact hz.mul (continuous_eval.measurable.comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).exp
    have hFp : ∀ᵐ p ∂μ, ∀ y, 0 < F (p, y) := by
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P) (ν := BM)).ae hpos]
        with p hp y
      exact mul_pos (hp 0 y t x 1 ht.le) (Real.exp_pos _)
    -- Independence factors each power into a Green moment and a Brownian MGF.
    have hsection (y : ℝ) : Integrable (fun p => F (p, y) ^ q) μ ∧
        (∫ p, F (p, y) ^ q ∂μ) ≤ C * Real.exp (q ^ 2 * |y| / 2) := by
      have hr := hgreen Ω P W hW Z hZ t ht htT y x
      have heq : (fun p : BrownianStartSample Ω =>
          Z p.1 (⟨(0, y, t, x), ht.le⟩, 1) ^ q * Real.exp (q * p.2 y)) =ᵐ[μ]
          (fun p => F (p, y) ^ q) := by
        filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P) (ν := BM)).ae hpos]
          with p hp
        dsimp only [F]
        rw [Real.mul_rpow (hp 0 y t x 1 ht.le).le (Real.exp_nonneg _), ← Real.exp_mul]
        rw [mul_comm q]
      refine ⟨(hr.1.mul_prod (hbm y).1).congr heq, ?_⟩
      rw [integral_congr_ae heq.symm]
      have hprodmean : (∫ p : BrownianStartSample Ω,
          Z p.1 (⟨(0, y, t, x), ht.le⟩, 1) ^ q * Real.exp (q * p.2 y) ∂μ) =
          (∫ ω, Z ω (⟨(0, y, t, x), ht.le⟩, 1) ^ q ∂P) *
            (∫ B, Real.exp (q * B y) ∂BM) :=
        integral_prod_mul (μ := P) (ν := BM)
          (fun ω : Ω => Z ω (⟨(0, y, t, x), ht.le⟩, 1) ^ q)
          (fun B : C(ℝ, ℝ) => Real.exp (q * B y))
      rw [hprodmean, (hbm y).2]
      exact mul_le_mul_of_nonneg_right hr.2 (Real.exp_nonneg _)
    have hexp := StationaryMean.gaussian_integral_exp_abs_le x (NNReal.mk t ht.le)
      T (q ^ 2 / 2) htT (by positivity)
    have heqexp : (fun y : ℝ => Real.exp (q ^ 2 * |y| / 2)) =
        (fun y => Real.exp ((q ^ 2 / 2) * |y|)) := by funext y; congr 1; ring
    have hnorm (y : ℝ) : (∫ p, ‖F (p, y) ^ q‖ ∂μ) = ∫ p, F (p, y) ^ q ∂μ := by
      apply integral_congr_ae
      filter_upwards [hFp] with p hp
      exact Real.norm_of_nonneg (Real.rpow_nonneg (hp y).le q)
    -- Fubini checks the mixed moment before applying Jensen pathwise.
    have hpower : Integrable (fun v => F v ^ q) (μ.prod ν) := by
      apply (integrable_prod_iff' (hFm.pow_const q).aestronglyMeasurable).mpr
      refine ⟨ae_of_all _ fun y => (hsection y).1, ?_⟩
      apply (hexp.1.const_mul C).mono'
        (hFm.pow_const q).stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
      filter_upwards [] with y
      rw [Real.norm_of_nonneg (integral_nonneg fun p => norm_nonneg _), hnorm y]
      simpa only [div_mul_eq_mul_div] using (hsection y).2
    have hmean : ∀ᵐ p ∂μ, Integrable (fun y => F (p, y)) ν ∧
        0 < brownianStartValue 0 (U p) t t.2 x ∧
        brownianStartValue 0 (U p) t t.2 x = ∫ y, F (p, y) ∂ν := by
      filter_upwards [hU] with p hp
      have hv := brownianStartValue_solution (Z p.1) p.2 0 0 (U p) hp t ht x
      have heq : (fun y => GreensCDRP.heat t (x - y) * F (p, y)) =
          (fun y => GreensCDRP.greenFunction (Z p.1) 1 0 y t x ht *
            (brownianTiltFamily p.2 0).1 y) := by
        funext y
        change GreensCDRP.heat t (x - y) *
          (Z p.1 (⟨(0, y, t, x), ht.le⟩, 1) * Real.exp (p.2 y)) =
          (GreensCDRP.heat (t - 0) (x - y) * Z p.1 (⟨(0, y, t, x), ht.le⟩, 1)) *
            Real.exp (p.2 y + 0 * y)
        simp only [sub_zero, zero_mul, add_zero]
        ring
      have hi : Integrable (fun y => F (p, y)) ν :=
        (StationaryMean.integrable_gaussian_iff_heat t ht x _).mpr
          (heq ▸ hv.2.2.2.1)
      refine ⟨hi, (U p).2 _, ?_⟩
      rw [StationaryMean.integral_gaussian_eq_heat t ht x _ hi, heq]
      exact hv.2.2.2.2.2.2
    have hYm : Measurable (fun p => brownianStartValue 0 (U p) t t.2 x) :=
      (ContinuousMap.measurable_eval _).comp (measurable_subtype_coe.comp hUm)
    have hjensen := StationaryMean.integrable_rpow_mixture μ ν F _ hYm.aemeasurable q hq
      hmean (hFp.mono fun _ hp => ae_of_all _ hp) hpower
    refine ⟨hjensen.1, hjensen.2.trans ?_⟩
    rw [integral_integral_swap hpower]
    calc
      (∫ y, (∫ p, F (p, y) ^ q ∂μ) ∂ν) ≤
          ∫ y, C * Real.exp (q ^ 2 * |y| / 2) ∂ν :=
        integral_mono hpower.integral_prod_right
          ((heqexp.symm ▸ hexp.1).const_mul C) (fun y => (hsection y).2)
      _ = C * ∫ y, Real.exp ((q ^ 2 / 2) * |y|) ∂ν := by rw [integral_const_mul, heqexp]
      _ ≤ C * ((2 * Real.exp (T * (q ^ 2 / 2) ^ 2 / 2)) *
          Real.exp ((q ^ 2 / 2) * |x|)) := mul_le_mul_of_nonneg_left hexp.2 hC.le
      _ ≤ K * Real.exp (q ^ 2 * |x| / 2) := by
        have hK : C * (2 * Real.exp (T * (q ^ 2 / 2) ^ 2 / 2)) ≤ K := le_max_right _ _
        simpa only [mul_assoc, div_mul_eq_mul_div] using
          (mul_le_mul_of_nonneg_right hK (Real.exp_nonneg (q ^ 2 * |x| / 2)))

/-- The Brownian-start height is integrable and square integrable at every
deterministic nonnegative time and spatial point; `SHE`, the moment step
before stationary additivity. -/
theorem stationary_brownian_start_height_integrable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution) (hUm : Measurable U)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
    (t : Set.Ici (0 : ℝ)) (x : ℝ) :
    Integrable (fun p => Real.log (brownianStartValue 0 (U p) t t.2 x)) (P.prod BM) ∧
      MemLp (fun p => Real.log (brownianStartValue 0 (U p) t t.2 x)) 2 (P.prod BM) := by
  obtain ⟨_, _, hp⟩ := stationary_brownian_start_power_window_bound 2 t (Or.inr (by norm_num))
  obtain ⟨_, _, hn⟩ := stationary_brownian_start_power_window_bound (-2) t (Or.inl (by norm_num))
  have hip := (hp Ω P W hW Z hZ BM hBM U hUm hU t le_rfl x).1
  have hin := (hn Ω P W hW Z hZ BM hBM U hUm hU t le_rfl x).1
  have hm := measurable_brownian_start_log_value U hUm 0 t t.2 x
  -- The positive and inverse second moments dominate the squared logarithm.
  have hs : Integrable (fun p => Real.log (brownianStartValue 0 (U p) t t.2 x) ^ 2)
      (P.prod BM) := by
    apply (hip.add hin).mono' (hm.pow_const (2 : ℕ)).aestronglyMeasurable
    filter_upwards [] with p
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hz : 0 < brownianStartValue 0 (U p) t t.2 x := (U p).2 _
    simpa only [Real.rpow_two, sq_abs, Pi.add_apply] using
      KPZInvariance.abs_log_rpow_le_rpow_add_rpow_neg hz (by norm_num : 0 ≤ (2 : ℝ))
  have hL2 := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hs
  exact ⟨hL2.integrable (by norm_num), hL2⟩

/-- A spatial source slice of the normalized Green field has a law depending
only on its duration; `lm:stat`, the time-translation step for stationary
additivity. Finite chaos shift laws determine the continuous-path law. -/
theorem StationaryMean.green_source_slice_time_shift_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (s r : ℝ) (hr : 0 < r) :
    IdentDistrib
      (fun ω => (⟨fun y => Z ω (⟨(s, y, s + r, 0), (le_add_of_nonneg_right hr.le)⟩, 1),
        (Z ω).continuous.comp (by fun_prop)⟩ : C(ℝ, ℝ)))
      (fun ω => (⟨fun y => Z ω (⟨(0, y, r, 0), hr.le⟩, 1),
        (Z ω).continuous.comp (by fun_prop)⟩ : C(ℝ, ℝ))) P P := by
  classical
  let K (a : ℝ) (ω : Ω) : C(ℝ, ℝ) :=
    ⟨fun y => Z ω (⟨(a, y, a + r, 0), le_add_of_nonneg_right hr.le⟩, 1),
      (Z ω).continuous.comp (by fun_prop)⟩
  have hKm (a : ℝ) : Measurable (K a) :=
    (ContinuousMap.continuous_precomp
      (⟨fun y => ((⟨(a, y, a + r, 0), le_add_of_nonneg_right hr.le⟩ :
        ↥GreensCDRP.timeOrderedQuadruples), (1 : ℝ)), by fun_prop⟩ :
        C(ℝ, ↥GreensCDRP.timeOrderedQuadruples × ℝ))).measurable.comp hZ.1
  have hdata := hZ
  obtain ⟨_, I, hI, hpoint⟩ := hdata
  have hlaw : IdentDistrib (K s) (K 0) P P := by
    apply PathLaws.identDistrib_continuous_of_fin_eval (hKm s).aemeasurable (hKm 0).aemeasurable
    intro n y
    -- Choose only the chaos sums supplied by the accepted Green characterization.
    have hbase (i : Fin n) := (hpoint 0 (y i) r 0 1 hr.le).1 hr
    have hshift (i : Fin n) := (hpoint s (y i) (s + r) 0 1
      (le_add_of_nonneg_right hr.le)).1 (lt_add_of_pos_right s hr)
    choose V hV he using hbase
    choose VS hVS heS using hshift
    have hVS' (i : Fin n) : GreensCDRP.HasChaosSeriesSum P I 1
        (fun k q => GreensCDRP.rhoK k (0 + s) (y i + 0) (r + s) (0 + 0) q /
          GreensCDRP.heat ((r + s) - (0 + s)) ((0 + 0) - (y i + 0))) (VS i) := by
      simpa only [zero_add, add_zero, add_comm r s] using hVS i
    have hc := (GreensCDRP.Provider.chaos_shift_covariance Ω P W I n
      (fun _ => 0) y (fun _ => r) (fun _ => 0) (fun _ => 1) s 0 V VS hW
      (fun k _ => hI k) (fun _ => hr) hV hVS').1.1
    have hleft : (fun ω i => K s ω (y i)) =ᵐ[P] (fun ω i => 1 + VS i ω) := by
      filter_upwards [ae_all_iff.mpr heS] with ω hω
      funext i
      exact hω i
    have hright : (fun ω i => K 0 ω (y i)) =ᵐ[P] (fun ω i => 1 + V i ω) := by
      filter_upwards [ae_all_iff.mpr he] with ω hω
      funext i
      simpa only [K, zero_add, ContinuousMap.coe_mk] using hω i
    have hm (a : ℝ) : AEMeasurable (fun ω i => K a ω (y i)) P :=
      (measurable_pi_iff.mpr fun i => (ContinuousMap.measurable_eval (y i)).comp (hKm a)).aemeasurable
    exact (IdentDistrib.of_ae_eq (hm s) hleft).trans
      (hc.trans (IdentDistrib.of_ae_eq (hm 0) hright).symm)
  simpa only [K, zero_add] using hlaw

/-- The squared heat kernel absorbs the solution's exponential second-moment
envelope with an inverse-square-root time factor; `SHE`, the spatial part of
the repaired Walsh integrand estimate. -/
theorem StationaryMean.integrable_heat_sq_exp_abs (T h x : ℝ)
    (hh : 0 < h) (hT : h ≤ T) :
    Integrable (fun y => GreensCDRP.heat h (x - y) ^ 2 * Real.exp (2 * |y|)) ∧
      (∫ y, GreensCDRP.heat h (x - y) ^ 2 * Real.exp (2 * |y|)) ≤
        (Real.exp T / Real.sqrt Real.pi) * Real.exp (2 * |x|) / Real.sqrt h := by
  -- Apply the Gaussian exponential bound at the halved variance.
  have hg := StationaryMean.gaussian_integral_exp_abs_le x (NNReal.mk (h / 2) (half_pos hh).le)
    (T / 2) 2 (div_le_div_of_nonneg_right hT (by norm_num)) (by norm_num)
  have hi := (StationaryMean.integrable_gaussian_iff_heat (h / 2) (half_pos hh) x _).mp hg.1
  have heq : (fun y => GreensCDRP.heat h (x - y) ^ 2 * Real.exp (2 * |y|)) =
      (fun y => (2 * Real.sqrt (Real.pi * h))⁻¹ *
        (GreensCDRP.heat (h / 2) (x - y) * Real.exp (2 * |y|))) := by
    funext y
    rw [StationaryMean.heat_sq_eq_half_time h (x - y) hh]
    ring
  refine ⟨heq.symm ▸ hi.const_mul _, ?_⟩
  rw [heq, integral_const_mul,
    ← StationaryMean.integral_gaussian_eq_heat (h / 2) (half_pos hh) x _ hg.1]
  have hpref : 0 ≤ (2 * Real.sqrt (Real.pi * h))⁻¹ := by positivity
  have hbound := mul_le_mul_of_nonneg_left hg.2 hpref
  refine hbound.trans_eq ?_
  norm_num only [show T / 2 * (2 : ℝ) ^ 2 / 2 = T by ring]
  rw [Real.sqrt_mul Real.pi_pos.le h]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hh).ne']
  ring_nf

/-- The squared terminal-point Walsh integrand has a spatial-probability
integral bounded by the inverse-square-root time gap and the exponential
terminal-space envelope; `SHE`, repaired short-time expansion. -/
theorem stationary_brownian_start_walsh_spatial_bound (T : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : GreensCDRP.SpaceTimeNoise Ω) (_hW : GreensCDRP.IsWhiteNoise P W)
        (Z : GreensCDRP.NormalizedGreenField Ω)
        (_hZ : GreensCDRP.IsNormalizedGreenField P W Z)
        (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
        (_hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
        (U : BrownianStartSample Ω → BrownianStartSolution) (_hUm : Measurable U)
        (_hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
        (t : ℝ) (_htT : t ≤ T) (s : Set.Ici (0 : ℝ)) (_hst : (s : ℝ) < t) (x : ℝ),
        Integrable (fun v : BrownianStartSample Ω × ℝ =>
          (GreensCDRP.heat (t - s) (x - v.2) * brownianStartValue 0 (U v.1) s s.2 v.2) ^ 2)
          ((P.prod BM).prod volume) ∧
        (∫ v : BrownianStartSample Ω × ℝ,
          (GreensCDRP.heat (t - s) (x - v.2) * brownianStartValue 0 (U v.1) s s.2 v.2) ^ 2
            ∂(P.prod BM).prod volume) ≤ C * Real.exp (2 * |x|) / Real.sqrt (t - s) := by
  obtain ⟨K, hK, hmom⟩ := stationary_brownian_start_power_window_bound 2 T (Or.inr (by norm_num))
  refine ⟨K * (Real.exp T / Real.sqrt Real.pi),
    mul_pos hK (div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr Real.pi_pos)), ?_⟩
  intro Ω _ P _ W hW Z hZ BM _ hBM U hUm hU t htT s hst x
  let μ := P.prod BM
  let F : BrownianStartSample Ω × ℝ → ℝ := fun v =>
    GreensCDRP.heat (t - s) (x - v.2) * brownianStartValue 0 (U v.1) s s.2 v.2
  have hsec (y : ℝ) : Integrable (fun p => brownianStartValue 0 (U p) s s.2 y ^ 2) μ ∧
      (∫ p, brownianStartValue 0 (U p) s s.2 y ^ 2 ∂μ) ≤ K * Real.exp (2 * |y|) := by
    simpa only [Real.rpow_two, show (2 : ℝ) ^ 2 * |y| / 2 = 2 * |y| by ring] using
      hmom Ω P W hW Z hZ BM hBM U hUm hU s (hst.le.trans htT) y
  let : LocallyCompactSpace (Set.Ici (0 : ℝ)) := isClosed_Ici.locallyCompactSpace
  have hUjoint : Measurable (fun v : BrownianStartSample Ω × ℝ =>
      brownianStartValue 0 (U v.1) s s.2 v.2) :=
    continuous_eval.measurable.comp
      (((measurable_subtype_coe.comp hUm).comp measurable_fst).prodMk (by fun_prop))
  have hFm : Measurable F := ((GreensCDRP.HeatKernel.continuous_heat_space (t - s)).measurable.comp
    (measurable_const.sub measurable_snd)).mul hUjoint
  -- Factor out the deterministic heat kernel before applying the moment bound.
  have hinner (y : ℝ) : (∫ p, F (p, y) ^ 2 ∂μ) ≤
      K * (GreensCDRP.heat (t - s) (x - y) ^ 2 * Real.exp (2 * |y|)) := by
    simp only [F, mul_pow]
    rw [integral_const_mul]
    have hb := mul_le_mul_of_nonneg_left (hsec y).2
      (sq_nonneg (GreensCDRP.heat (t - s) (x - y)))
    exact hb.trans_eq (by ring)
  have hspace := StationaryMean.integrable_heat_sq_exp_abs T (t - s) x
    (sub_pos.mpr hst) ((sub_le_self t s.2).trans htT)
  have hproduct : Integrable (fun v => F v ^ 2) (μ.prod volume) := by
    apply (integrable_prod_iff' (hFm.pow_const (2 : ℕ)).aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun y => ?_, ?_⟩
    · simpa only [F, mul_pow] using
        ((hsec y).1.const_mul (GreensCDRP.heat (t - s) (x - y) ^ 2))
    · apply (hspace.1.const_mul K).mono'
        (hFm.pow_const (2 : ℕ)).stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
      filter_upwards [] with y
      rw [Real.norm_of_nonneg (integral_nonneg fun p => norm_nonneg _)]
      have heq : (∫ p, ‖F (p, y) ^ 2‖ ∂μ) = ∫ p, F (p, y) ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with p
        exact Real.norm_of_nonneg (sq_nonneg (F (p, y)))
      rw [heq]
      exact hinner y
  refine ⟨hproduct, ?_⟩
  -- Spatial Gaussian integration produces the inverse-square-root time gap.
  rw [integral_prod_symm _ hproduct]
  calc
    (∫ y, (∫ p, F (p, y) ^ 2 ∂μ)) ≤
        ∫ y, K * (GreensCDRP.heat (t - s) (x - y) ^ 2 * Real.exp (2 * |y|)) :=
      integral_mono hproduct.integral_prod_right (hspace.1.const_mul K) hinner
    _ = K * ∫ y, GreensCDRP.heat (t - s) (x - y) ^ 2 * Real.exp (2 * |y|) := integral_const_mul _ _
    _ ≤ K * ((Real.exp T / Real.sqrt Real.pi) * Real.exp (2 * |x|) / Real.sqrt (t - s)) :=
      mul_le_mul_of_nonneg_left hspace.2 hK.le
    _ = (K * (Real.exp T / Real.sqrt Real.pi)) * Real.exp (2 * |x|) / Real.sqrt (t - s) := by ring

/-- The causal terminal-point integrand has squared L² norm bounded by
`C exp(2|x|) sqrt(t)`; `SHE`, the repaired weighted stochastic Fubini estimate.
The integrand is zero off the causal interval, with its solution value guarded. -/
theorem stationary_brownian_start_walsh_terminal_bound (T : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : GreensCDRP.SpaceTimeNoise Ω) (_hW : GreensCDRP.IsWhiteNoise P W)
        (Z : GreensCDRP.NormalizedGreenField Ω) (_hZ : GreensCDRP.IsNormalizedGreenField P W Z)
        (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
        (_hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
        (U : BrownianStartSample Ω → BrownianStartSolution) (_hUm : Measurable U)
        (_hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
        (t : ℝ) (_ht : 0 < t) (_htT : t ≤ T) (x : ℝ),
        let F := fun v : ℝ × (BrownianStartSample Ω × ℝ) =>
          if hs : v.1 ∈ Set.Ioo 0 t then GreensCDRP.heat (t - v.1) (x - v.2.2) *
            brownianStartValue 0 (U v.2.1) v.1 hs.1.le v.2.2 else 0
        Integrable (fun v => F v ^ 2)
          ((volume.restrict (Set.Ioo 0 t)).prod ((P.prod BM).prod volume)) ∧
        (∫ v, F v ^ 2 ∂(volume.restrict (Set.Ioo 0 t)).prod ((P.prod BM).prod volume)) ≤
          C * Real.exp (2 * |x|) * Real.sqrt t := by
  classical
  obtain ⟨C, hC, hspatial⟩ := stationary_brownian_start_walsh_spatial_bound T
  refine ⟨2 * C, mul_pos two_pos hC, ?_⟩
  intro Ω _ P _ W hW Z hZ BM _ hBM U hUm hU t ht htT x
  dsimp only
  let μ := (P.prod BM).prod (volume : Measure ℝ)
  let ν := (volume : Measure ℝ).restrict (Set.Ioo 0 t)
  let F := fun v : ℝ × (BrownianStartSample Ω × ℝ) =>
    if hs : v.1 ∈ Set.Ioo 0 t then GreensCDRP.heat (t - v.1) (x - v.2.2) *
      brownianStartValue 0 (U v.2.1) v.1 hs.1.le v.2.2 else 0
  let E := {v : ℝ × (BrownianStartSample Ω × ℝ) | v.1 ∈ Set.Ioo 0 t}
  let : LocallyCompactSpace (Set.Ici (0 : ℝ)) := isClosed_Ici.locallyCompactSpace
  have htrue : Measurable (fun v : E => GreensCDRP.heat (t - v.1.1) (x - v.1.2.2) *
      brownianStartValue 0 (U v.1.2.1) v.1.1 v.2.1.le v.1.2.2) := by
    have hu : Measurable (fun v : E => brownianStartValue 0 (U v.1.2.1)
        v.1.1 v.2.1.le v.1.2.2) := by
      have hpath : Measurable (fun v : E => (U v.1.2.1).1) :=
        measurable_subtype_coe.comp (hUm.comp
          (measurable_fst.comp (measurable_snd.comp measurable_subtype_coe)))
      have hpoint : Measurable (fun v : E =>
          ((⟨v.1.1 - 0, sub_nonneg.mpr v.2.1.le⟩ : Set.Ici (0 : ℝ)), v.1.2.2)) := by fun_prop
      exact continuous_eval.measurable.comp (hpath.prodMk hpoint)
    have hh : Measurable (fun v : E => GreensCDRP.heat (t - v.1.1) (x - v.1.2.2)) :=
      GreensCDRP.measurable_heat.comp
        (show Measurable (fun v : E => (t - v.1.1, x - v.1.2.2)) from by fun_prop)
    exact hh.mul hu
  have hFm : Measurable F := Measurable.dite htrue measurable_const
    (measurableSet_Ioo.preimage measurable_fst)
  have hsection (s : ℝ) (hs : s ∈ Set.Ioo 0 t) :
      Integrable (fun v => F (s, v) ^ 2) μ ∧
        (∫ v, F (s, v) ^ 2 ∂μ) ≤ C * Real.exp (2 * |x|) / Real.sqrt (t - s) := by
    simpa only [F, dite_eq_left hs] using
      hspatial Ω P W hW Z hZ BM hBM U hUm hU t htT ⟨s, hs.1.le⟩ hs.2 x
  have htime := StationaryMean.integral_inv_sqrt_gap t ht
  have hdom : Integrable (fun s => (C * Real.exp (2 * |x|)) * (Real.sqrt (t - s))⁻¹) ν :=
    htime.1.const_mul _
  -- The inverse-square-root majorant integrates the spatial second-moment bound.
  have hproduct : Integrable (fun v => F v ^ 2) (ν.prod μ) := by
    apply (integrable_prod_iff (hFm.pow_const (2 : ℕ)).aestronglyMeasurable).mpr
    refine ⟨(ae_restrict_mem measurableSet_Ioo).mono fun s hs => (hsection s hs).1, ?_⟩
    apply hdom.mono'
      (hFm.pow_const (2 : ℕ)).stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg fun v => norm_nonneg _)]
    have heq : (∫ v, ‖F (s, v) ^ 2‖ ∂μ) = ∫ v, F (s, v) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with v
      exact Real.norm_of_nonneg (sq_nonneg (F (s, v)))
    rw [heq]
    simpa only [div_eq_mul_inv] using (hsection s hs).2
  refine ⟨hproduct, ?_⟩
  rw [integral_prod _ hproduct]
  calc
    (∫ s, (∫ v, F (s, v) ^ 2 ∂μ) ∂ν) ≤
        ∫ s, (C * Real.exp (2 * |x|)) * (Real.sqrt (t - s))⁻¹ ∂ν := by
      apply integral_mono_ae hproduct.integral_prod_left hdom
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      simpa only [div_eq_mul_inv] using (hsection s hs).2
    _ = (C * Real.exp (2 * |x|)) * (2 * Real.sqrt t) := by
      rw [integral_const_mul, htime.2]
    _ = (2 * C) * Real.exp (2 * |x|) * Real.sqrt t := by ring

end KPZErgodicity

end
