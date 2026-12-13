module

public import KPZErgodicity.Main.Green.StationaryMeanTestedSlope
public import KPZErgodicity.Main.Green.StationaryMeanCalibrationCusp
public import KPZErgodicity.Main.Green.StationaryMeanCalibrationCovariance
public import GaussianAnalysis.Frozen.BI.A1Mollifier.ExistsRealMollifier
public import GaussianAnalysis.Frozen.BI.A1Mollifier.RescaleProperties
public import PathLaws.Frozen.BI.P6MaximalTail.BrownianExpAbsMaxMoment
public import PathLaws.Frozen.BI.P6MaximalTail.PathAbsMaxLeIff
public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianRealIffDriftOneZero
public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDriftAemeasurableZero

@[expose] public section

/-! # Removing the stationary calibration mollifier

Source: `SHE`, `lm:stat`, lane B repair item 2, at fixed cusp decay.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace KPZErgodicity

private theorem measurable_weighted_mass (w : C(ℝ, ℝ)) (r : ℝ) :
    Measurable (fun B : C(ℝ, ℝ) => ∫ x, w x * Real.exp (r * B x)) := by
  exact ((w.continuous.measurable.comp measurable_snd).mul
    (continuous_eval.measurable.const_mul r).exp).stronglyMeasurable.integral_prod_right'.measurable

private theorem mollifier_delta_limit (ρ : ℕ → GaussianAnalysis.RealMollifier)
    (hr : Tendsto (fun n => (ρ n).radius) atTop (𝓝 0)) (B : C(ℝ, ℝ)) :
    Tendsto (fun n => ∫ x, (ρ n).toFun x * Real.exp (B x)) atTop
      (𝓝 (Real.exp (B 0))) := by
  -- Continuity at the origin controls the centered integral on the shrinking support.
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp
    ((Real.continuous_exp.comp B.continuous).continuousAt (x := 0)) (ε / 2) (half_pos hε)
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hr.eventually (gt_mem_nhds hδ))
  refine ⟨k, fun n hn => ?_⟩
  have he : (∫ x, (ρ n).toFun x * Real.exp (B x)) - Real.exp (B 0) =
      ∫ x, (ρ n).toFun x * (Real.exp (B x) - Real.exp (B 0)) := by
    simp_rw [mul_sub]
    have hi : Integrable (fun x => (ρ n).toFun x * Real.exp (B x)) :=
      ((ρ n).smooth.continuous.mul (Real.continuous_exp.comp B.continuous)).integrable_of_hasCompactSupport
        (ρ n).compactSupport.mul_right
    rw [integral_sub hi ((ρ n).integrable.mul_const _),
      integral_mul_const, (ρ n).integral_eq_one, one_mul]
  rw [Real.dist_eq, he]
  have hb := norm_integral_le_of_norm_le ((ρ n).integrable.mul_const (ε / 2))
    (ae_of_all volume fun x => show ‖(ρ n).toFun x *
      (Real.exp (B x) - Real.exp (B 0))‖ ≤ (ρ n).toFun x * (ε / 2) from by
      by_cases hx : (ρ n).toFun x = 0
      · simp only [hx, zero_mul, norm_zero, le_refl]
      · rw [norm_mul, Real.norm_of_nonneg ((ρ n).nonneg x)]
        apply mul_le_mul_of_nonneg_left _ ((ρ n).nonneg x)
        apply le_of_lt (hd ?_)
        rw [Real.dist_eq, sub_zero]
        exact (abs_le.mpr ((ρ n).support_subset (subset_tsupport _ hx))).trans_lt (hk n hn))
  rw [integral_mul_const, (ρ n).integral_eq_one, one_mul] at hb
  exact hb.trans_lt (half_lt_self hε)

private theorem cusp_inverse_moment
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (a : ℝ) (ha : 0 < a) (k : ℕ) (hk : 0 < k) :
    Integrable (fun B : C(ℝ, ℝ) => (∫ x, Real.exp (-a * |x|) * Real.exp (B x))⁻¹ ^ k) BM := by
  let φ : C(ℝ, ℝ) := ⟨fun x => Real.exp (-a * |x|), by fun_prop⟩
  have hφ (x) : |φ x| ≤ 1 * Real.exp (-a * |x|) := by
    exact (abs_of_pos (Real.exp_pos _)).le.trans_eq (one_mul _).symm
  have hp := StationaryMean.brownian_initial_tested_mass_inverse_moment
    (Measure.dirac ()) BM hBM φ (fun x => Real.exp_pos _) a 1 ha hφ k (by exact_mod_cast hk)
  have hm : Measurable (fun B : C(ℝ, ℝ) => (∫ x, φ x * Real.exp (B x))⁻¹ ^ k) := by
    simpa only [one_mul, Pi.inv_apply] using ((measurable_weighted_mass φ 1).inv.pow_const k)
  apply (measurePreserving_snd (μ := Measure.dirac ()) (ν := BM)).integrable_comp
    hm.aestronglyMeasurable |>.mp
  apply hp.2.congr
  filter_upwards [hp.1] with p hp
  change _ = (∫ x, φ x * Real.exp (p.2 x))⁻¹ ^ k
  rw [Real.rpow_neg hp.2.le, Real.rpow_natCast, inv_pow]

private theorem cusp_numerator_square_integrable
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (a : ℝ) (ha : 6 < a) :
    Integrable (fun B : C(ℝ, ℝ) =>
      (∫ x, Real.exp (-2 * a * |x|) * Real.exp (2 * B x)) ^ 2) BM := by
  -- Normalize the exponential density and apply probability Jensen at power two.
  have ha₀ : 0 < a := by linarith only [ha]
  let w := StationaryMean.calibrationDensity (2 * a)
  have hw : Measurable w := by
    change Measurable (fun x : ℝ => (2 * a) * Real.exp (-(2 * a) * |x|) / 2)
    fun_prop
  have hwn (x) : 0 ≤ w x := by dsimp [w, StationaryMean.calibrationDensity]; positivity
  let ν := volume.withDensity (fun x => ENNReal.ofReal (w x))
  have : IsProbabilityMeasure ν := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        (StationaryMean.calibrationDensity_mass (2 * a) (by positivity)).1
        (ae_of_all _ hwn), (StationaryMean.calibrationDensity_mass (2 * a) (by positivity)).2,
      ENNReal.ofReal_one]
  have hwf (x) : w x = a * Real.exp (-2 * a * |x|) := by
    dsimp [w, StationaryMean.calibrationDensity]
    rw [show -(2 * a) * |x| = -2 * a * |x| by ring]
    ring
  have hi (r : ℝ) (hr : r ^ 2 / 2 < 2 * a) :
      Integrable (fun v : C(ℝ, ℝ) × ℝ => Real.exp (r * v.1 v.2)) (BM.prod ν) := by
    have ht := (brownian_tested_exponential_integrable BM hBM
      ⟨fun x => Real.exp (-2 * a * |x|), by fun_prop⟩ (fun _ => Real.exp_nonneg _)
      (2 * a) 1 r hr (fun x => by
        change |Real.exp (-2 * a * |x|)| ≤ _
        rw [abs_of_pos (Real.exp_pos _), one_mul, neg_mul])).1
    rw [show BM.prod ν = (BM.prod volume).withDensity
      (fun v => ENNReal.ofReal (w v.2)) from prod_withDensity_right hw.ennreal_ofReal]
    apply (integrable_withDensity_iff_integrable_smul' (hw.comp measurable_snd).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr
    simp only [Function.comp_apply, ENNReal.toReal_ofReal (hwn _), smul_eq_mul]
    simpa only [hwf, mul_assoc, ContinuousMap.coe_mk] using ht.const_mul a
  have h₂ := hi 2 (by nlinarith only [ha])
  have h₄ := hi 4 (by nlinarith only [ha])
  let Y := fun B : C(ℝ, ℝ) => ∫ x, Real.exp (2 * B x) ∂ν
  have hm : Measurable Y :=
    (continuous_eval.measurable.const_mul 2).exp.stronglyMeasurable.integral_prod_right'.measurable
  have hp := (StationaryMean.integrable_rpow_mixture BM ν
    (fun v => Real.exp (2 * v.1 v.2)) Y hm.aemeasurable 2 (Or.inr (by norm_num))
    (h₂.prod_right_ae.mono fun _ h => ⟨h, integral_exp_pos h, rfl⟩)
    (ae_of_all _ fun _ => ae_of_all _ fun _ => Real.exp_pos _) (by
      convert h₄ using 1
      funext v
      rw [← Real.exp_mul]
      congr 1
      ring)).1
  have he (B : C(ℝ, ℝ)) : Y B =
      a * ∫ x, Real.exp (-2 * a * |x|) * Real.exp (2 * B x) := by
    dsimp [Y, ν]
    rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hwn _), smul_eq_mul]
    simp only [hwf, mul_assoc, integral_const_mul]
  have he' (B) : (a ^ 2)⁻¹ * Y B ^ (2 : ℝ) =
      (∫ x, Real.exp (-2 * a * |x|) * Real.exp (2 * B x)) ^ 2 := by
    rw [he, Real.rpow_two, mul_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ha₀.ne'), one_mul]
  exact (hp.const_mul (a ^ 2)⁻¹).congr (ae_of_all _ he')

private theorem compact_brownian_envelope
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0) :
    ∃ J : C(ℝ, ℝ) → ℝ, Measurable J ∧ (∀ B, 0 ≤ J B) ∧
      Integrable (fun B => J B ^ 2) BM ∧
      ∀ B x, |x| ≤ 1 → Real.exp (B x) ≤ J B := by
  -- The positive and reflected negative half-paths have the exact Brownian laws.
  let H (b : Bool) (B : C(ℝ, ℝ)) : C(ℝ≥0, ℝ) :=
    ⟨fun u => B (if b then (u : ℝ) else -(u : ℝ)), by
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop⟩
  have hm (b) : Measurable (H b) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    exact ContinuousMap.measurable_eval _
  have hmax (b) : Measurable (fun B => PathLaws.pathAbsMax 1 (H b B)) :=
    (ContinuousMap.continuous_restrict (Icc (0 : ℝ≥0) 1)).norm.measurable.comp (hm b)
  have hb := (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero BM (fun B => B)).mpr hBM
  have hlaw (b) : IsBrownianReal (fun u B => H b B u) BM := by
    cases b
    · exact hb.2.1
    · exact hb.1
  let E := fun b B => Real.exp (PathLaws.pathAbsMax 1 (H b B))
  have hs (b) : Integrable (fun B => E b B ^ 2) BM := by
    simpa only [E, ← Real.exp_nat_mul, Nat.cast_ofNat] using
      (PathLaws.brownian_exp_abs_max_moment BM (H b) (hlaw b) 1 2).1
  refine ⟨fun B => E true B + E false B, (hmax true).exp.add (hmax false).exp,
    fun B => add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _), ?_, ?_⟩
  · apply ((hs true).add (hs false)).const_mul 2 |>.mono' (by fun_prop)
    filter_upwards [] with B
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change (E true B + E false B) ^ 2 ≤ 2 * (E true B ^ 2 + E false B ^ 2)
    nlinarith only [sq_nonneg (E true B - E false B)]
  · intro B x hx
    have hbound (b) (u : ℝ≥0) (hu : u ≤ 1) : Real.exp (H b B u) ≤ E b B :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans
        ((PathLaws.pathAbsMax_le_iff 1 (H b B) _).mp le_rfl u hu))
    rcases le_total 0 x with hx₀ | hx₀
    · exact (hbound true ⟨x, hx₀⟩ (by exact_mod_cast (abs_le.mp hx).2)).trans
        (le_add_of_nonneg_right (Real.exp_nonneg _))
    · have h := hbound false ⟨-x, neg_nonneg.mpr hx₀⟩
        (by exact_mod_cast (neg_le.mp (abs_le.mp hx).1))
      change Real.exp (B (- -x)) ≤ E false B at h
      rw [neg_neg] at h
      exact h.trans (le_add_of_nonneg_left (Real.exp_nonneg _))

private theorem weighted_mass_comparison (w v : C(ℝ, ℝ)) (B : C(ℝ, ℝ))
    (r c C : ℝ) (hw : ∀ x, 0 ≤ w x) (hc : 0 ≤ c)
    (hl : ∀ x, c * w x ≤ v x) (hu : ∀ x, v x ≤ C * w x)
    (hi : Integrable (fun x => w x * Real.exp (r * B x))) :
    Integrable (fun x => v x * Real.exp (r * B x)) ∧
      c * (∫ x, w x * Real.exp (r * B x)) ≤ ∫ x, v x * Real.exp (r * B x) ∧
      (∫ x, v x * Real.exp (r * B x)) ≤ C * ∫ x, w x * Real.exp (r * B x) := by
  have hn (x) : 0 ≤ v x := (mul_nonneg hc (hw x)).trans (hl x)
  have hv : Integrable (fun x => v x * Real.exp (r * B x)) := by
    apply (hi.const_mul C).mono' (by fun_prop)
    filter_upwards [] with x
    rw [Real.norm_of_nonneg (mul_nonneg (hn x) (Real.exp_nonneg _))]
    exact (mul_le_mul_of_nonneg_right (hu x) (Real.exp_nonneg _)).trans_eq (mul_assoc _ _ _)
  refine ⟨hv, ?_, ?_⟩
  · rw [← integral_const_mul]
    exact integral_mono (hi.const_mul c) hv (fun x =>
      (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (hl x) (Real.exp_nonneg _)))
  · rw [← integral_const_mul]
    exact integral_mono hv (hi.const_mul C) (fun x =>
      (mul_le_mul_of_nonneg_right (hu x) (Real.exp_nonneg _)).trans_eq (mul_assoc _ _ _))

/-- The stationary Brownian height mean equals the unmollified cusp slope,
with both Brownian coefficients integrable; `SHE`, `lm:stat`, lane B repair 2. -/
theorem stationary_brownian_start_mean_eq_calibration_cusp
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution) (hUm : Measurable U)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
    (a : ℝ) (ha : 6 < a) :
    let M := fun B : C(ℝ, ℝ) => ∫ x, Real.exp (-a * |x|) * Real.exp (B x)
    let N := fun B : C(ℝ, ℝ) => ∫ x, Real.exp (-2 * a * |x|) * Real.exp (2 * B x)
    (∀ᵐ B ∂BM, Integrable (fun x => Real.exp (-a * |x|) * Real.exp (B x)) ∧
      0 < M B ∧ Integrable (fun x => Real.exp (-2 * a * |x|) * Real.exp (2 * B x))) ∧
    Integrable (fun B => (M B)⁻¹) BM ∧
    Integrable (fun B => N B / (M B) ^ 2) BM ∧
    ∀ s : Ici (0 : ℝ),
      Integrable (fun p => Real.log (brownianStartValue 0 (U p) s s.2 0)) (P.prod BM) ∧
      (∫ p, Real.log (brownianStartValue 0 (U p) s s.2 0) ∂P.prod BM) =
        s * (a ^ 2 / 2 - a * (∫ B, (M B)⁻¹ ∂BM) -
          (1 / 2) * ∫ B, (N B / (M B) ^ 2) ∂BM) := by
  classical
  dsimp only
  let M := fun B : C(ℝ, ℝ) => ∫ x, Real.exp (-a * |x|) * Real.exp (B x)
  let N := fun B : C(ℝ, ℝ) => ∫ x, Real.exp (-2 * a * |x|) * Real.exp (2 * B x)
  have ha₀ : 0 < a := by linarith only [ha]
  let w : C(ℝ, ℝ) := ⟨fun x => Real.exp (-a * |x|), by fun_prop⟩
  let v : C(ℝ, ℝ) := ⟨fun x => Real.exp (-2 * a * |x|), by fun_prop⟩
  have hw (x) : |w x| ≤ 1 * Real.exp (-a * |x|) := by
    change |Real.exp _| ≤ _
    rw [abs_of_pos (Real.exp_pos _), one_mul]
  have hv (x) : |v x| ≤ 1 * Real.exp (-(2 * a) * |x|) := by
    change |Real.exp _| ≤ _
    rw [abs_of_pos (Real.exp_pos _), one_mul, neg_mul]
  have hM := brownian_initial_tested_mass_domain BM hBM w (fun _ => Real.exp_pos _) a 1 ha₀ hw
  have hN := (brownian_tested_exponential_integrable BM hBM v (fun _ => Real.exp_nonneg _)
    (2 * a) 1 2 (by nlinarith only [ha]) hv).1.prod_right_ae
  have hdomain : ∀ᵐ B ∂BM, Integrable (fun x => w x * Real.exp (B x)) ∧
      0 < M B ∧ Integrable (fun x => v x * Real.exp (2 * B x)) := by
    filter_upwards [hM, hN] with B hB hB'
    exact ⟨hB.1, hB.2, hB'⟩
  have hMm : Measurable M := by
    simpa only [M, w, ContinuousMap.coe_mk, one_mul] using measurable_weighted_mass w 1
  have hNm : Measurable N := measurable_weighted_mass v 2
  have hNi (B) : 0 ≤ N B := integral_nonneg fun _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  -- Inverse moments and Jensen's second moment give the two limiting coefficients.
  have hMi₂ := cusp_inverse_moment BM hBM a ha₀ 2 (by norm_num)
  have hMi₄ := cusp_inverse_moment BM hBM a ha₀ 4 (by norm_num)
  have hNs := cusp_numerator_square_integrable BM hBM a ha
  have hMi : Integrable (fun B => (M B)⁻¹) BM := by
    apply ((integrable_const (1 : ℝ)).add hMi₂).div_const 2 |>.mono'
      hMm.inv.aestronglyMeasurable
    filter_upwards [hdomain] with B hB
    simp only [Pi.inv_apply, Pi.add_apply]
    change ‖(M B)⁻¹‖ ≤ (1 + (M B)⁻¹ ^ 2) / 2
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hB.2.1.le)]
    nlinarith only [sq_nonneg ((M B)⁻¹ - 1)]
  have hR : Integrable (fun B => N B / M B ^ 2) BM := by
    apply (hNs.add hMi₄).div_const 2 |>.mono' (hNm.div (hMm.pow_const 2)).aestronglyMeasurable
    filter_upwards [hdomain] with B hB
    simp only [Pi.div_apply, Pi.add_apply]
    change ‖N B / M B ^ 2‖ ≤ (N B ^ 2 + (M B)⁻¹ ^ 4) / 2
    rw [Real.norm_of_nonneg (div_nonneg (hNi B) (sq_nonneg _)), div_eq_mul_inv, ← inv_pow]
    nlinarith only [sq_nonneg (N B - (M B)⁻¹ ^ 2)]
  obtain ⟨J, hJm, hJn, hJs, hJbound⟩ := compact_brownian_envelope BM hBM
  have hJM : Integrable (fun B => J B / M B) BM := by
    apply (hJs.add hMi₂).div_const 2 |>.mono' (hJm.div hMm).aestronglyMeasurable
    filter_upwards [hdomain] with B hB
    simp only [Pi.div_apply, Pi.add_apply]
    change ‖J B / M B‖ ≤ (J B ^ 2 + (M B)⁻¹ ^ 2) / 2
    rw [Real.norm_of_nonneg (div_nonneg (hJn B) hB.2.1.le), div_eq_mul_inv]
    nlinarith only [sq_nonneg (J B - (M B)⁻¹)]
  -- Rescale one radius-one mollifier, keeping its exact function and radius.
  obtain ⟨ρ₀, hρ₀⟩ := GaussianAnalysis.exists_realMollifier 1 zero_lt_one
  let η : ℕ → {r : ℝ // 0 < r} := fun n => ⟨1 / ((n : ℝ) + 1), by positivity⟩
  have hη (n) : (η n : ℝ) ≤ 1 := by
    dsimp [η]
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hηlim : Tendsto (fun n => (η n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let ρ : ℕ → GaussianAnalysis.RealMollifier := fun n =>
    { toFun := ρ₀.rescale (η n), radius := η n, radius_pos := (η n).2
      smooth := (ρ₀.rescale_properties (η n)).1
      even := (ρ₀.rescale_properties (η n)).2.1
      nonneg := (ρ₀.rescale_properties (η n)).2.2.1
      support_subset := by simpa only [hρ₀, one_mul] using (ρ₀.rescale_properties (η n)).2.2.2.1
      integrable := (ρ₀.rescale_properties (η n)).2.2.2.2.1
      integral_eq_one := (ρ₀.rescale_properties (η n)).2.2.2.2.2 }
  choose φ hconv hφconv hreg hlo hup hcusp hpos A hA hφ hφ₂ using
    fun n => StationaryMean.exists_smooth_calibration_cusp a ha₀ (ρ n)
  let m := fun n (B : C(ℝ, ℝ)) => ∫ x, φ n x * Real.exp (B x)
  let q := fun n (B : C(ℝ, ℝ)) => ∫ x, (φ n x) ^ 2 * Real.exp (2 * B x)
  let d := fun n (B : C(ℝ, ℝ)) => ∫ x, (ρ n).toFun x * Real.exp (B x)
  have hmm (n) : Measurable (m n) := by simpa only [one_mul] using measurable_weighted_mass (φ n) 1
  have hqm (n) : Measurable (q n) := measurable_weighted_mass ⟨fun x => φ n x ^ 2, by fun_prop⟩ 2
  have hdm (n) : Measurable (d n) := by
    simpa only [d, ContinuousMap.coe_mk, one_mul] using
      measurable_weighted_mass ⟨(ρ n).toFun, (ρ n).smooth.continuous⟩ 1
  have hdi (n) (B : C(ℝ, ℝ)) : Integrable (fun x => (ρ n).toFun x * Real.exp (B x)) :=
    ((ρ n).smooth.continuous.mul (Real.continuous_exp.comp B.continuous)).integrable_of_hasCompactSupport
      (ρ n).compactSupport.mul_right
  have hdn (n B) : 0 ≤ d n B := integral_nonneg fun x =>
    mul_nonneg ((ρ n).nonneg x) (Real.exp_nonneg _)
  have hqn (n B) : 0 ≤ q n B := integral_nonneg fun x =>
    mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
  have hex (t : ℝ) : Real.exp t ^ 2 = Real.exp (2 * t) := by
    rw [← Real.exp_nat_mul, Nat.cast_ofNat]
  -- Integrate the comparisons and their squares on the same spatial domain.
  have hb (n B) (hB : Integrable (fun x => w x * Real.exp (B x)) ∧
      0 < M B ∧ Integrable (fun x => v x * Real.exp (2 * B x))) :
      Integrable (fun x => φ n x * Real.exp (B x)) ∧
      Integrable (fun x => φ n x ^ 2 * Real.exp (2 * B x)) ∧
      Real.exp (-a * (η n : ℝ)) * M B ≤ m n B ∧
      m n B ≤ Real.exp (a * (η n : ℝ)) * M B ∧
      Real.exp (-a * (η n : ℝ)) ^ 2 * N B ≤ q n B ∧
      q n B ≤ Real.exp (a * (η n : ℝ)) ^ 2 * N B := by
    have h₁ := weighted_mass_comparison w (φ n) B 1 _ _ (fun _ => Real.exp_nonneg _)
      (Real.exp_nonneg _) (hlo n) (hup n) (by simpa only [one_mul] using hB.1)
    have he (x) : v x = w x ^ 2 := by
      change Real.exp (-2 * a * |x|) = Real.exp (-a * |x|) ^ 2
      rw [hex]; congr 1; ring
    have h₂ := weighted_mass_comparison v ⟨fun x => φ n x ^ 2, by fun_prop⟩ B 2
      (Real.exp (-a * (η n : ℝ)) ^ 2) (Real.exp (a * (η n : ℝ)) ^ 2)
      (fun _ => Real.exp_nonneg _) (sq_nonneg _)
      (fun x => by rw [he, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) (hlo n x) 2)
      (fun x => by rw [he, ← mul_pow]; exact pow_le_pow_left₀ (hpos n x).le (hup n x) 2) hB.2.2
    exact ⟨by simpa only [one_mul] using h₁.1, h₂.1,
      by simpa only [one_mul, w, ρ, M, m, ContinuousMap.coe_mk] using h₁.2.1,
      by simpa only [one_mul, w, ρ, M, m, ContinuousMap.coe_mk] using h₁.2.2, h₂.2⟩
  have hmp (n B) (hB : 0 < M B) (hl : Real.exp (-a * (η n : ℝ)) * M B ≤ m n B) :
      0 < m n B := (mul_pos (Real.exp_pos _) hB).trans_le hl
  have hlim : ∀ᵐ B ∂BM, Tendsto (fun n => d n B / m n B) atTop (𝓝 ((M B)⁻¹)) ∧
      Tendsto (fun n => q n B / m n B ^ 2) atTop (𝓝 (N B / M B ^ 2)) := by
    filter_upwards [hdomain,
      (PathLaws.is_two_sided_brownian_with_drift_aemeasurable_zero BM (fun B => B) 1 0 hBM).2]
      with B hB hpin
    have hel (c : ℝ) : Tendsto (fun n => Real.exp (c * (η n : ℝ))) atTop (𝓝 1) := by
      exact Real.tendsto_exp_nhds_zero_nhds_one.comp (by
        simpa only [mul_zero] using hηlim.const_mul c)
    have hm : Tendsto (fun n => m n B) atTop (𝓝 (M B)) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa only [one_mul] using (hel (-a)).mul_const (M B))
        (by simpa only [one_mul] using (hel a).mul_const (M B))
        (fun n => (hb n B hB).2.2.1) (fun n => (hb n B hB).2.2.2.1)
    have hq : Tendsto (fun n => q n B) atTop (𝓝 (N B)) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa only [one_pow, one_mul] using ((hel (-a)).pow 2).mul_const (N B))
        (by simpa only [one_pow, one_mul] using ((hel a).pow 2).mul_const (N B))
        (fun n => (hb n B hB).2.2.2.2.1) (fun n => (hb n B hB).2.2.2.2.2)
    have hd := mollifier_delta_limit ρ hηlim B
    rw [hpin, Real.exp_zero] at hd
    have hd' : Tendsto (fun n => d n B / m n B) atTop (𝓝 (1 / M B)) := hd.div hm hB.2.1.ne'
    exact ⟨by simpa only [one_div] using hd', hq.div (hm.pow 2) (pow_ne_zero _ hB.2.1.ne')⟩
  -- Uniform bounds use only radius at most one; the derivative constant may vary with n.
  have hbound (n) : ∀ᵐ B ∂BM,
      ‖d n B / m n B‖ ≤ Real.exp a * (J B / M B) ∧
      ‖q n B / m n B ^ 2‖ ≤ Real.exp (4 * a) * (N B / M B ^ 2) := by
    filter_upwards [hdomain] with B hB
    have hMpos := hB.2.1
    have hh := hb n B hB
    have hpm := hmp n B hB.2.1 hh.2.2.1
    have hl : Real.exp (-a) * M B ≤ m n B := by
      apply le_trans _ hh.2.2.1
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith only [ha₀, hη n])) hB.2.1.le
    have hu : q n B ≤ Real.exp a ^ 2 * N B := hh.2.2.2.2.2.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_nonneg _)
        (Real.exp_le_exp.mpr (mul_le_of_le_one_right ha₀.le (hη n))) 2) (hNi B))
    have hd : d n B ≤ J B := by
      have ht := integral_mono (hdi n B) ((ρ n).integrable.mul_const (J B)) (fun x => ?_)
      · simpa only [integral_mul_const, (ρ n).integral_eq_one, one_mul] using ht
      · by_cases hx : (ρ n).toFun x = 0
        · simp only [hx, zero_mul, le_refl]
        · exact mul_le_mul_of_nonneg_left (hJbound B x
            ((abs_le.mpr ((ρ n).support_subset (subset_tsupport _ hx))).trans (hη n))) ((ρ n).nonneg x)
    constructor
    · rw [Real.norm_of_nonneg (div_nonneg (hdn n B) hpm.le)]
      calc
        _ ≤ J B / (Real.exp (-a) * M B) := div_le_div₀ (hJn B) hd (by positivity) hl
        _ = Real.exp a * (J B / M B) := by rw [Real.exp_neg]; field_simp
    · rw [Real.norm_of_nonneg (div_nonneg (hqn n B) (sq_nonneg _))]
      calc
        _ ≤ (Real.exp a ^ 2 * N B) / (Real.exp (-a) * M B) ^ 2 :=
          div_le_div₀ (by positivity) hu (by positivity) (pow_le_pow_left₀ (by positivity) hl 2)
        _ = Real.exp (4 * a) * (N B / M B ^ 2) := by
          rw [show Real.exp (4 * a) = Real.exp a ^ 4 by rw [← Real.exp_nat_mul, Nat.cast_ofNat],
            Real.exp_neg]
          field_simp
  have hdint (n) : Integrable (fun B => d n B / m n B) BM :=
    (hJM.const_mul (Real.exp a)).mono' ((hdm n).div (hmm n)).aestronglyMeasurable
      ((hbound n).mono fun _ h => h.1)
  have hqint (n) : Integrable (fun B => q n B / m n B ^ 2) BM :=
    (hR.const_mul (Real.exp (4 * a))).mono' ((hqm n).div ((hmm n).pow_const 2)).aestronglyMeasurable
      ((hbound n).mono fun _ h => h.2)
  have hdlim := tendsto_integral_of_dominated_convergence _
    (fun n => (hdint n).aestronglyMeasurable) (hJM.const_mul (Real.exp a))
    (fun n => (hbound n).mono fun _ h => h.1) (hlim.mono fun _ h => h.1)
  have hqlim := tendsto_integral_of_dominated_convergence _
    (fun n => (hqint n).aestronglyMeasurable) (hR.const_mul (Real.exp (4 * a)))
    (fun n => (hbound n).mono fun _ h => h.2) (hlim.mono fun _ h => h.2)
  refine ⟨hdomain, hMi, hR, fun s => ?_⟩
  have ht (n) := stationary_brownian_start_mean_eq_tested_slope_mul_time
    P W hW Z hZ BM hBM U hUm hU (φ n) (hpos n) (hreg n) a (A n) ha (hφ n) (hφ₂ n) s
  refine ⟨(ht 0).2.2.2.1, ?_⟩
  have hproj (f : C(ℝ, ℝ) → ℝ) (hf : Measurable f) :
      (∫ p : BrownianStartSample Ω, f p.2 ∂P.prod BM) = ∫ B, f B ∂BM := by
    rw [← integral_map_of_stronglyMeasurable measurable_snd hf.stronglyMeasurable,
      Measure.map_snd_prod, measure_univ, one_smul]
  have heq (n) : (∫ p, Real.log (brownianStartValue 0 (U p) s s.2 0) ∂P.prod BM) =
      s * (a ^ 2 / 2 - a * (∫ B, d n B / m n B ∂BM) -
        (1 / 2) * ∫ B, q n B / m n B ^ 2 ∂BM) := by
    -- The cusp identity turns the drift numerator into its mass and delta terms.
    have hLeq : (fun p : BrownianStartSample Ω =>
        (∫ x, deriv (deriv (φ n : ℝ → ℝ)) x * Real.exp (p.2 x)) / (2 * m n p.2))
        =ᵐ[P.prod BM] (fun p => a ^ 2 / 2 - a * (d n p.2 / m n p.2)) := by
      filter_upwards [(measurePreserving_snd (μ := P) (ν := BM)).quasiMeasurePreserving.ae hdomain]
        with p hp
      have hi := (hb n p.2 hp).1
      have hmpos := hmp n p.2 hp.2.1 (hb n p.2 hp).2.2.1
      simp_rw [hcusp n, sub_mul]
      rw [integral_sub (by simpa only [mul_assoc] using hi.const_mul (a ^ 2))
        (by simpa only [mul_assoc] using (hdi n p.2).const_mul (2 * a))]
      simp_rw [mul_assoc, integral_const_mul]
      change (a ^ 2 * m n p.2 - 2 * (a * d n p.2)) / (2 * m n p.2) = _
      field_simp [hmpos.ne']
    rw [(ht n).2.2.2.2, integral_congr_ae hLeq]
    change (s : ℝ) * ((∫ p : BrownianStartSample Ω,
      (fun B => a ^ 2 / 2 - a * (d n B / m n B)) p.2 ∂P.prod BM) -
      (1 / 2) * ∫ p : BrownianStartSample Ω,
        (fun B => q n B / m n B ^ 2) p.2 ∂P.prod BM) = _
    rw [hproj (fun B => a ^ 2 / 2 - a * (d n B / m n B))
        (measurable_const.sub (((hdm n).div (hmm n)).const_mul a)),
      hproj (fun B => q n B / m n B ^ 2) ((hqm n).div ((hmm n).pow_const 2)),
      integral_sub (integrable_const _) ((hdint n).const_mul a), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  -- The left side is constant in the scale, so uniqueness gives the fixed-a formula.
  have hconstant := tendsto_const_nhds (x := ∫ p,
    Real.log (brownianStartValue 0 (U p) s s.2 0) ∂P.prod BM) (f := atTop (α := ℕ))
  have hl : Tendsto (fun n => a ^ 2 / 2 - a * (∫ B, d n B / m n B ∂BM) -
      (1 / 2) * ∫ B, q n B / m n B ^ 2 ∂BM) atTop
      (𝓝 (a ^ 2 / 2 - a * (∫ B, (M B)⁻¹ ∂BM) -
        (1 / 2) * ∫ B, N B / M B ^ 2 ∂BM)) :=
    (tendsto_const_nhds.sub (hdlim.const_mul a)).sub (hqlim.const_mul (1 / 2))
  exact tendsto_nhds_unique hconstant ((hl.const_mul (s : ℝ)).congr (fun n => (heq n).symm))

end KPZErgodicity
