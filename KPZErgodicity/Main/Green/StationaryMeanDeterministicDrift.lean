module

public import KPZErgodicity.Main.Green.StationaryMeanWeightedFubini
public import KPZErgodicity.Main.Green.StationaryMeanWalshEnvelope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-! # Deterministic heat term of the stationary tested mass

Source labels: `SHE`, `lm:stat`, and lane B repair 1. The heat kernel has
diffusivity one half. Spatial Fubini below uses the original Brownian path
and the literal deterministic term in the tested-mass expansion.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZErgodicity.StationaryMean

/-- Heat averaging preserves the exponential decay exponent of a continuous
test, uniformly over bounded positive times; `SHE`, `lm:stat`, lane B repair 1.
This applies in particular to the continuous second derivative of the test. -/
theorem tested_heat_decay_bound
    (φ : C(ℝ, ℝ)) (a A T : ℝ) (ha : 0 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|))
    (t : ℝ) (ht : 0 < t) (htT : t ≤ T) (y : ℝ) :
    Integrable (fun x => φ x * GreensCDRP.heat t (x - y)) ∧
      |∫ x, φ x * GreensCDRP.heat t (x - y)| ≤
        (A * (2 * Real.exp (T * a ^ 2 / 2))) * Real.exp (-a * |y|) := by
  have hA : 0 ≤ A := by
    have h0 := (abs_nonneg (φ 0)).trans (hφ 0)
    simpa only [abs_zero, mul_zero, Real.exp_zero, mul_one] using h0
  -- The Gaussian exponential moment controls the displacement from the center.
  obtain ⟨hgi, hgb⟩ := gaussian_integral_exp_abs_le 0 (NNReal.mk t ht.le) T a htT ha.le
  have hheat (z : ℝ) : GreensCDRP.heat t (0 - z) = GreensCDRP.heat t z := by
    simpa only [sub_zero] using GreensCDRP.heat_sub_comm t z 0
  have hi : Integrable (fun z => GreensCDRP.heat t z * Real.exp (a * |z|)) := by
    simpa only [hheat] using (integrable_gaussian_iff_heat t ht 0 _).mp hgi
  have hb : (∫ z, GreensCDRP.heat t z * Real.exp (a * |z|)) ≤
      2 * Real.exp (T * a ^ 2 / 2) := by
    rw [integral_gaussian_eq_heat t ht 0 _ hgi] at hgb
    simpa only [hheat, abs_zero, mul_zero, Real.exp_zero, mul_one] using hgb
  -- Translate the spatial integration variable before applying the envelope.
  have hshift : (∫ x, φ x * GreensCDRP.heat t (x - y)) =
      ∫ z, φ (y + z) * GreensCDRP.heat t z := by
    simpa only [add_sub_cancel_left] using
      (integral_add_left_eq_self (fun x => φ x * GreensCDRP.heat t (x - y)) y).symm
  have htest (z : ℝ) : |φ (y + z)| ≤
      (A * Real.exp (-a * |y|)) * Real.exp (a * |z|) := by
    have htriangle : |y| ≤ |y + z| + |z| := by
      simpa only [add_sub_cancel_right] using abs_sub (y + z) z
    calc
      _ ≤ A * Real.exp (-a * |y + z|) := hφ _
      _ ≤ A * Real.exp (-a * |y| + a * |z|) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hA
        have hmul := mul_le_mul_of_nonneg_left htriangle ha.le
        linarith only [hmul]
      _ = _ := by rw [Real.exp_add, mul_assoc]
  refine ⟨integrable_tested_heat_kernel φ a A ha hφ t y ht, ?_⟩
  rw [hshift, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ z, (A * Real.exp (-a * |y|)) *
        (GreensCDRP.heat t z * Real.exp (a * |z|)) := by
      apply norm_integral_le_of_norm_le (hi.const_mul _) (ae_of_all _ fun z => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (GreensCDRP.HeatKernel.heat_nonneg t z)]
      exact (mul_le_mul_of_nonneg_right (htest z)
        (GreensCDRP.HeatKernel.heat_nonneg t z)).trans_eq (by ring)
    _ = (A * Real.exp (-a * |y|)) *
        ∫ z, GreensCDRP.heat t z * Real.exp (a * |z|) := integral_const_mul _ _
    _ ≤ (A * Real.exp (-a * |y|)) * (2 * Real.exp (T * a ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_left hb (mul_nonneg hA (Real.exp_nonneg _))
    _ = _ := by ring

/-- The second derivative of the source's `C²` test has a heat average with
the same exponential decay, uniformly for `0 < h ≤ 1`; `SHE`, `lm:stat`,
lane B repair 1. Its spatial integrability is explicit. -/
theorem test_second_deriv_heat_decay_bound
    (φ : C(ℝ, ℝ)) (hreg : ContDiff ℝ 2 φ) (a A : ℝ) (ha : 0 < a)
    (hφ₂ : ∀ x, |deriv (deriv φ) x| ≤ A * Real.exp (-a * |x|))
    (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (y : ℝ) :
    Integrable (fun x => deriv (deriv φ) x * GreensCDRP.heat h (x - y)) ∧
      |∫ x, deriv (deriv φ) x * GreensCDRP.heat h (x - y)| ≤
        (A * (2 * Real.exp (a ^ 2 / 2))) * Real.exp (-a * |y|) := by
  have hdreg : ContDiff ℝ 1 (deriv φ) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) φ from hreg)).2.2
  simpa only [ContinuousMap.coe_mk, one_mul] using tested_heat_decay_bound
    ⟨deriv (deriv φ), hdreg.continuous_deriv_one⟩ a A 1 ha hφ₂ h hh hh1 y

/-- Bounds on the test and its second derivative imply the same decay for
its first derivative, by Taylor's formula on a unit interval; `SHE`,
`lm:stat`, lane B repair 1. No first-derivative hypothesis is needed. -/
theorem test_deriv_decay_bound
    (φ : C(ℝ, ℝ)) (hreg : ContDiff ℝ 2 φ) (a A : ℝ) (ha : 0 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|))
    (hφ₂ : ∀ x, |deriv (deriv φ) x| ≤ A * Real.exp (-a * |x|)) (x : ℝ) :
    |deriv φ x| ≤ (3 * A * Real.exp a) * Real.exp (-a * |x|) := by
  have hA : 0 ≤ A := by
    have h0 := (abs_nonneg (φ 0)).trans (hφ 0)
    simpa only [abs_zero, mul_zero, Real.exp_zero, mul_one] using h0
  have hdreg : ContDiff ℝ 1 (deriv φ) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) φ from hreg)).2.2
  have hdc := hreg.continuous_deriv (by norm_num)
  have hddc := hdreg.continuous_deriv_one
  -- Integration by parts gives the unit-interval Taylor remainder exactly.
  have hFTC : (∫ u in x..x + 1, deriv φ u) = φ (x + 1) - φ x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => (hreg.differentiable (by norm_num) u).hasDerivAt)
      (hdc.intervalIntegrable _ _)
  have hTaylor := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun u : ℝ => x + 1 - u) (v := deriv φ)
    (u' := fun _ => (-1 : ℝ)) (v' := deriv (deriv φ))
    (by fun_prop) hdc.continuousOn
    (fun u _ => by
      convert! ((hasDerivAt_id u).neg.const_add (x + 1)) using 1)
    (fun u _ => (hdreg.differentiable one_ne_zero u).hasDerivAt)
    (continuous_const.intervalIntegrable x (x + 1)) (hddc.intervalIntegrable _ _)
  simp only [sub_self, zero_mul, add_sub_cancel_left, one_mul,
    intervalIntegral.integral_const_mul, hFTC] at hTaylor
  have hformula : deriv φ x = φ (x + 1) - φ x -
      ∫ u in x..x + 1, (x + 1 - u) * deriv (deriv φ) u := by
    linarith only [hTaylor]
  -- Every point of the unit interval loses at most the factor exp(a).
  have hlocal (u : ℝ) (hu : u ∈ Icc x (x + 1)) :
      Real.exp (-a * |u|) ≤ Real.exp a * Real.exp (-a * |x|) := by
    have hdist : |x - u| ≤ 1 := abs_le.mpr
      ⟨by linarith only [hu.2], by linarith only [hu.1]⟩
    have htriangle : |x| ≤ |u| + 1 := by
      have habs := abs_sub_abs_le_abs_sub x u
      linarith only [habs, hdist]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_left htriangle ha.le
    linarith only [hm]
  have hlocalφ (u : ℝ) (hu : u ∈ Icc x (x + 1)) :
      |φ u| ≤ A * Real.exp a * Real.exp (-a * |x|) :=
    (hφ u).trans ((mul_le_mul_of_nonneg_left (hlocal u hu) hA).trans_eq (by ring))
  have hrem : |∫ u in x..x + 1, (x + 1 - u) * deriv (deriv φ) u| ≤
      A * Real.exp a * Real.exp (-a * |x|) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := x) (b := x + 1) (C := A * Real.exp a * Real.exp (-a * |x|))
      (f := fun u => (x + 1 - u) * deriv (deriv φ) u) (fun u hu => ?_)
    · simpa only [add_sub_cancel_left, abs_one, mul_one, Real.norm_eq_abs] using hb
    · rw [uIoc_of_le (by linarith only : x ≤ x + 1)] at hu
      have hkernel : |x + 1 - u| ≤ 1 := abs_le.mpr
        ⟨by linarith only [hu.2], by linarith only [hu.1]⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hkernel).trans
        ((hφ₂ u).trans ((mul_le_mul_of_nonneg_left (hlocal u ⟨hu.1.le, hu.2⟩)
          hA).trans_eq (by ring)))
  rw [hformula]
  calc
    _ ≤ |φ (x + 1) - φ x| +
        |∫ u in x..x + 1, (x + 1 - u) * deriv (deriv φ) u| := abs_sub _ _
    _ ≤ (|φ (x + 1)| + |φ x|) +
        |∫ u in x..x + 1, (x + 1 - u) * deriv (deriv φ) u| :=
      add_le_add (abs_sub _ _) le_rfl
    _ ≤ (A * Real.exp a * Real.exp (-a * |x|) +
        A * Real.exp a * Real.exp (-a * |x|)) + A * Real.exp a * Real.exp (-a * |x|) :=
      add_le_add (add_le_add (hlocalφ (x + 1) ⟨by linarith only, le_rfl⟩)
        (hlocalφ x ⟨le_rfl, by linarith only⟩)) hrem
    _ = _ := by ring

private theorem exp_decay_norm_bound (f : ℝ → ℝ) (a A : ℝ) (ha : 0 < a)
    (hf : ∀ x, |f x| ≤ A * Real.exp (-a * |x|)) (x : ℝ) : ‖f x‖ ≤ A := by
  have hA : 0 ≤ A := by
    simpa only [abs_zero, mul_zero, Real.exp_zero, mul_one] using
      (abs_nonneg (f 0)).trans (hf 0)
  rw [Real.norm_eq_abs]
  exact (hf x).trans (mul_le_of_le_one_right hA (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (abs_nonneg x))))

private theorem gaussian_scaled_heat
    (φ : C(ℝ, ℝ)) (a A : ℝ) (ha : 0 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|)) (t : ℝ) (ht : 0 < t) (y : ℝ) :
    Integrable (fun x => φ x * GreensCDRP.heat t (x - y)) ∧
    Integrable (fun z : ℝ => φ (y + Real.sqrt t * z)) (gaussianReal 0 1) ∧
    (∫ x, φ x * GreensCDRP.heat t (x - y)) =
      ∫ z : ℝ, φ (y + Real.sqrt t * z) ∂gaussianReal 0 1 := by
  have hmap : (gaussianReal 0 1).map (fun z : ℝ => y + Real.sqrt t * z) =
      gaussianReal y (NNReal.mk t ht.le) := by
    rw [show (fun z : ℝ => y + Real.sqrt t * z) =
      (fun z : ℝ => y + z) ∘ (fun z : ℝ => Real.sqrt t * z) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      mul_zero, mul_one, gaussianReal_map_const_add, zero_add]
    congr 1
    exact Subtype.ext (Real.sq_sqrt ht.le)
  have hg : Integrable φ (gaussianReal y (NNReal.mk t ht.le)) :=
    (integrable_const A).mono' φ.continuous.aestronglyMeasurable
      (ae_of_all _ (exp_decay_norm_bound φ a A ha hφ))
  refine ⟨integrable_tested_heat_kernel φ a A ha hφ t y ht,
    (integrable_const A).mono' (by fun_prop)
      (ae_of_all _ fun _ => exp_decay_norm_bound φ a A ha hφ _), ?_⟩
  calc
    _ = ∫ x, GreensCDRP.heat t (y - x) * φ x :=
      integral_congr_ae (ae_of_all _ fun x => by rw [GreensCDRP.heat_sub_comm, mul_comm])
    _ = ∫ x, φ x ∂gaussianReal y (NNReal.mk t ht.le) :=
      (integral_gaussian_eq_heat t ht y φ hg).symm
    _ = _ := by
      rw [← hmap]
      exact integral_map (by fun_prop) φ.continuous.aestronglyMeasurable

private theorem tested_heat_tendsto_zero_real
    (φ : C(ℝ, ℝ)) (a A : ℝ) (ha : 0 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|)) (y : ℝ) :
    Tendsto (fun h : ℝ => ∫ x, φ x * GreensCDRP.heat h (x - y))
      (𝓝[>] 0) (𝓝 (φ y)) := by
  have htime : Tendsto (fun h : ℝ => h.toNNReal) (𝓝[>] 0) (𝓝[>] (0 : ℝ≥0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [Real.toNNReal_zero] using
        continuous_real_toNNReal.continuousAt.tendsto.mono_left
          (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from inf_le_left)
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact Real.toNNReal_pos.mpr hh
  apply ((tested_heat_tendsto_zero φ a A ha hφ y).2.comp htime).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  simp only [Function.comp_apply, Real.coe_toNNReal h hh.le]

/-- The heat average of the continuous second derivative tends to its
initial value from positive real times; `SHE`, `lm:stat`, lane B repair 1.
The spatial integrals are integrable at every positive time. -/
theorem test_second_deriv_heat_tendsto_zero
    (φ : C(ℝ, ℝ)) (hreg : ContDiff ℝ 2 φ) (a A : ℝ) (ha : 0 < a)
    (hφ₂ : ∀ x, |deriv (deriv φ) x| ≤ A * Real.exp (-a * |x|)) (y : ℝ) :
    (∀ h : ℝ, 0 < h →
      Integrable (fun x => deriv (deriv φ) x * GreensCDRP.heat h (x - y))) ∧
    Tendsto (fun h : ℝ => ∫ x, deriv (deriv φ) x * GreensCDRP.heat h (x - y))
      (𝓝[>] 0) (𝓝 (deriv (deriv φ) y)) := by
  have hdreg : ContDiff ℝ 1 (deriv φ) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) φ from hreg)).2.2
  let ψ : C(ℝ, ℝ) := ⟨deriv (deriv φ), hdreg.continuous_deriv_one⟩
  exact ⟨fun h hh => integrable_tested_heat_kernel ψ a A ha hφ₂ h y hh,
    tested_heat_tendsto_zero_real ψ a A ha hφ₂ y⟩

/-- Differentiating the tested heat average gives half the heat average of
its second derivative; `SHE`, `lm:stat`, lane B repair 1. Gaussian integration
by parts fixes the diffusivity-one-half normalization. -/
theorem tested_heat_hasDerivAt
    (φ : C(ℝ, ℝ)) (hreg : ContDiff ℝ 2 φ) (a A : ℝ) (ha : 0 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|))
    (hφ₂ : ∀ x, |deriv (deriv φ) x| ≤ A * Real.exp (-a * |x|))
    (t : ℝ) (ht : 0 < t) (y : ℝ) :
    Integrable (fun x => φ x * GreensCDRP.heat t (x - y)) ∧
    Integrable (fun x => deriv (deriv φ) x * GreensCDRP.heat t (x - y)) ∧
    HasDerivAt (fun h : ℝ => ∫ x, φ x * GreensCDRP.heat h (x - y))
      ((∫ x, deriv (deriv φ) x * GreensCDRP.heat t (x - y)) / 2) t := by
  have hdreg : ContDiff ℝ 1 (deriv φ) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) φ from hreg)).2.2
  let ψ : C(ℝ, ℝ) := ⟨deriv (deriv φ), hdreg.continuous_deriv_one⟩
  let M := 3 * A * Real.exp a
  have hdB (x : ℝ) : ‖deriv φ x‖ ≤ M :=
    exp_decay_norm_bound (deriv φ) a M ha (test_deriv_decay_bound φ hreg a A ha hφ hφ₂) x
  have hM : 0 ≤ M := (norm_nonneg (deriv φ 0)).trans (hdB 0)
  have hz : Integrable (fun z : ℝ => |z|) (gaussianReal 0 1) := by
    simpa only [id_eq, Real.norm_eq_abs] using
      ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by norm_num)).norm
  let F := fun h z : ℝ => φ (y + Real.sqrt h * z)
  let F' := fun h z : ℝ => deriv φ (y + Real.sqrt h * z) * (z / (2 * Real.sqrt h))
  -- The derivative has one Gaussian first-moment majorant on h > t/2.
  have hbound (z h : ℝ) (hh : h ∈ Ioi (t / 2)) :
      ‖F' h z‖ ≤ (M / (2 * Real.sqrt (t / 2))) * |z| := by
    have hh0 := (half_pos ht).trans hh
    dsimp only [F']
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : 0 < 2 * Real.sqrt h)]
    calc
      _ ≤ M * (|z| / (2 * Real.sqrt h)) :=
        mul_le_mul_of_nonneg_right (hdB _) (by positivity)
      _ ≤ M * (|z| / (2 * Real.sqrt (t / 2))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (abs_nonneg _)
          (by positivity) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh.le) (by norm_num))) hM
      _ = _ := by ring
  have hdiff (z h : ℝ) (hh : h ∈ Ioi (t / 2)) :
      HasDerivAt (fun s => F s z) (F' h z) h := by
    have hh0 := (half_pos ht).trans hh
    convert! (hreg.differentiable (by norm_num) (y + Real.sqrt h * z)).hasDerivAt.comp h
      (((Real.hasDerivAt_sqrt hh0.ne').mul_const z).const_add y) using 1
    ring
  obtain ⟨_, hD⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (Ioi_mem_nhds (half_lt_self ht))
    (Eventually.of_forall fun h => (φ.continuous.comp (by fun_prop)).aestronglyMeasurable)
    (gaussian_scaled_heat φ a A ha hφ t ht y).2.1
    ((hdreg.continuous.comp (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ hbound) (hz.const_mul _) (ae_of_all _ hdiff)
  -- Transfer the Gaussian coordinate to the derivative of q by the accepted IBP.
  let q := fun z : ℝ => deriv φ (y + Real.sqrt t * z)
  have hq : ContDiff ℝ 1 q :=
    hdreg.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hqD (z : ℝ) : HasDerivAt q
      (deriv (deriv φ) (y + Real.sqrt t * z) * Real.sqrt t) z := by
    convert! (hdreg.differentiable one_ne_zero (y + Real.sqrt t * z)).hasDerivAt.comp z
      (((hasDerivAt_id z).const_mul (Real.sqrt t)).const_add y) using 1
    simp only [mul_one]
  have hqprod : Integrable (fun z => z * q z) (gaussianReal 0 1) := by
    apply (hz.const_mul M).mono' (continuous_id.mul hq.continuous).aestronglyMeasurable
    apply ae_of_all
    intro z
    change ‖z * q z‖ ≤ M * |z|
    rw [norm_mul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hdB _) (abs_nonneg z)).trans_eq (mul_comm _ _)
  have hqderiv : Integrable (deriv q) (gaussianReal 0 1) := by
    apply (integrable_const (A * Real.sqrt t)).mono' hq.continuous_deriv_one.aestronglyMeasurable
    apply ae_of_all
    intro z
    rw [(hqD z).deriv, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg t)]
    exact mul_le_mul_of_nonneg_right (exp_decay_norm_bound (deriv (deriv φ)) a A ha hφ₂ _)
      (Real.sqrt_nonneg t)
  have hIBP := (GaussianAnalysis.integral_deriv_gaussianReal_standard_of_integrable_provider
    q hq hqprod hqderiv).2.2
  have hvalue : (∫ z, F' t z ∂gaussianReal 0 1) =
      (∫ x, deriv (deriv φ) x * GreensCDRP.heat t (x - y)) / 2 := by
    calc
      _ = (∫ z, z * q z ∂gaussianReal 0 1) / (2 * Real.sqrt t) := by
        rw [← integral_div]
        apply integral_congr_ae (ae_of_all _ fun z => ?_)
        dsimp only [F', q]
        ring
      _ = (∫ z, deriv q z ∂gaussianReal 0 1) / (2 * Real.sqrt t) := by rw [hIBP]
      _ = ((∫ z, deriv (deriv φ) (y + Real.sqrt t * z) ∂gaussianReal 0 1) *
          Real.sqrt t) / (2 * Real.sqrt t) := by
        have he (z : ℝ) := (hqD z).deriv
        simp_rw [he]
        rw [integral_mul_const]
      _ = (∫ z, deriv (deriv φ) (y + Real.sqrt t * z) ∂gaussianReal 0 1) / 2 := by
        field_simp [(Real.sqrt_pos.mpr ht).ne']
      _ = _ := congrArg (fun v : ℝ => v / 2) (gaussian_scaled_heat ψ a A ha hφ₂ t ht y).2.2.symm
  rw [hvalue] at hD
  refine ⟨(gaussian_scaled_heat φ a A ha hφ t ht y).1,
    (gaussian_scaled_heat ψ a A ha hφ₂ t ht y).1, hD.congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioi_mem_nhds ht] with h hh
  exact (gaussian_scaled_heat φ a A ha hφ h hh y).2.2

/-- The pointwise deterministic heat increment is the time integral of
half the averaged second derivative, including the endpoint at zero;
`SHE`, `lm:stat`, lane B repair 1. Spatial and time integrability are explicit. -/
theorem tested_heat_sub_eq_integral_second_deriv
    (φ : C(ℝ, ℝ)) (hreg : ContDiff ℝ 2 φ) (a A : ℝ) (ha : 0 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|))
    (hφ₂ : ∀ x, |deriv (deriv φ) x| ≤ A * Real.exp (-a * |x|))
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (y : ℝ) :
    Integrable (fun x => φ x * GreensCDRP.heat t (x - y)) ∧
    (∀ h ∈ Icc 0 t, Integrable (fun x => deriv (deriv φ) x * GreensCDRP.heat h (x - y))) ∧
    IntervalIntegrable (fun h : ℝ => ∫ x, deriv (deriv φ) x * GreensCDRP.heat h (x - y))
      volume 0 t ∧
    (∫ x, φ x * GreensCDRP.heat t (x - y)) - φ y =
      (1 / 2 : ℝ) * ∫ h in 0..t, ∫ x, deriv (deriv φ) x * GreensCDRP.heat h (x - y) := by
  let K := fun h : ℝ => ∫ x, deriv (deriv φ) x * GreensCDRP.heat h (x - y)
  have hdreg : ContDiff ℝ 1 (deriv φ) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) φ from hreg)).2.2
  -- Joint measurability and the bounded heat envelope give time integrability.
  have hj : Measurable (fun v : ℝ × ℝ =>
      deriv (deriv φ) v.2 * GreensCDRP.heat v.1 (v.2 - y)) :=
    (hdreg.continuous_deriv_one.measurable.comp measurable_snd).mul
      (GreensCDRP.measurable_heat.comp (show Measurable
        (fun v : ℝ × ℝ => (v.1, v.2 - y)) from by fun_prop))
  have hKm : Measurable K := hj.stronglyMeasurable.integral_prod_right'.measurable
  let C := (A * (2 * Real.exp (a ^ 2 / 2))) * Real.exp (-a * |y|)
  have hKi : IntervalIntegrable K volume 0 t := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr
    apply (((continuous_const : Continuous (fun _ : ℝ => C)).integrableOn_Icc
      (a := 0) (b := t)).mono_set Ioc_subset_Icc_self).mono' hKm.aestronglyMeasurable.restrict
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ fun h hh => (test_second_deriv_heat_decay_bound
      φ hreg a A ha hφ₂ h hh.1 (hh.2.trans ht1) y).2
  have hspace (h : ℝ) (hh : h ∈ Icc 0 t) :
      Integrable (fun x => deriv (deriv φ) x * GreensCDRP.heat h (x - y)) := by
    rcases hh.1.eq_or_lt with heq | hpos
    · subst h
      convert! (integrable_zero ℝ ℝ volume) using 1
      funext x
      simp only [GreensCDRP.HeatKernel.heat_eq_zero_of_nonpos (le_refl (0 : ℝ)),
        mul_zero, Pi.zero_apply]
    · exact (test_second_deriv_heat_decay_bound φ hreg a A ha hφ₂ h hpos
        (hh.2.trans ht1) y).1
  -- FTC with endpoint limits uses the accepted heat convergence at zero.
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht
    (f := fun h : ℝ => ∫ x, φ x * GreensCDRP.heat h (x - y))
    (f' := fun h => K h / 2)
    (fun h hh => (tested_heat_hasDerivAt φ hreg a A ha hφ hφ₂ h hh.1 y).2.2)
    (hKi.div_const 2) (tested_heat_tendsto_zero_real φ a A ha hφ y)
    ((tested_heat_hasDerivAt φ hreg a A ha hφ hφ₂ t ht y).2.2.continuousAt.tendsto.mono_left
      inf_le_left)
  refine ⟨(integrable_tested_heat_kernel φ a A ha hφ t y ht), hspace, hKi, ?_⟩
  calc
    _ = ∫ h in 0..t, K h / 2 := hFTC.symm
    _ = (∫ h in 0..t, K h) / 2 := intervalIntegral.integral_div _ _
    _ = _ := by ring

end KPZErgodicity.StationaryMean

namespace KPZErgodicity

/-- Lebesgue Fubini identifies the literal deterministic drift in the tested
mass expansion with the heat difference tested against the same initial
Brownian profile; `SHE`, `lm:stat`, lane B repair 1. Both spatial forms and
their sample integrability are retained explicitly. -/
theorem stationary_brownian_start_drift_eq_heat_difference
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution) (hUm : Measurable U)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
    (φ : C(ℝ, ℝ)) (hφpos : ∀ x, 0 < φ x) (a A : ℝ) (ha : 6 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|))
    (t : ℝ) (ht : 0 < t) :
    let μ := P.prod BM
    let H := fun (p : BrownianStartSample Ω) x =>
      ∫ y, GreensCDRP.heat t (x - y) * Real.exp (p.2 y)
    let D := fun (p : BrownianStartSample Ω) =>
      ∫ x, φ x * (H p x - Real.exp (p.2 x))
    Integrable D μ ∧
      Integrable (fun p => ∫ y,
        ((∫ x, φ x * GreensCDRP.heat t (x - y)) - φ y) * Real.exp (p.2 y)) μ ∧
      (∀ᵐ p ∂μ,
        Integrable (fun v : ℝ × ℝ =>
          φ v.1 * GreensCDRP.heat t (v.1 - v.2) * Real.exp (p.2 v.2)) ∧
        Integrable (fun y =>
          (∫ x, φ x * GreensCDRP.heat t (x - y)) * Real.exp (p.2 y)) ∧
        Integrable (fun y =>
          ((∫ x, φ x * GreensCDRP.heat t (x - y)) - φ y) * Real.exp (p.2 y)) ∧
        (∫ x, φ x * H p x) =
          ∫ y, (∫ x, φ x * GreensCDRP.heat t (x - y)) * Real.exp (p.2 y) ∧
        D p = ∫ y,
          ((∫ x, φ x * GreensCDRP.heat t (x - y)) - φ y) * Real.exp (p.2 y)) := by
  let μ := P.prod BM
  let H := fun (p : BrownianStartSample Ω) x =>
    ∫ y, GreensCDRP.heat t (x - y) * Real.exp (p.2 y)
  let D := fun (p : BrownianStartSample Ω) =>
    ∫ x, φ x * (H p x - Real.exp (p.2 x))
  -- Use precisely the heat term and its domain from the accepted expansion.
  obtain ⟨J, _, hexpansion⟩ := stationary_brownian_start_tested_mass_expansion
    P W hW Z hZ BM hBM U hUm hU φ hφpos a A ha hφ
  obtain ⟨_, X, _, _, _, _, hDi, _, hpath⟩ := hexpansion t ht
  have hresult : ∀ᵐ p ∂μ,
      Integrable (fun v : ℝ × ℝ =>
        φ v.1 * GreensCDRP.heat t (v.1 - v.2) * Real.exp (p.2 v.2)) ∧
      Integrable (fun y =>
        (∫ x, φ x * GreensCDRP.heat t (x - y)) * Real.exp (p.2 y)) ∧
      Integrable (fun y =>
        ((∫ x, φ x * GreensCDRP.heat t (x - y)) - φ y) * Real.exp (p.2 y)) ∧
      (∫ x, φ x * H p x) =
        ∫ y, (∫ x, φ x * GreensCDRP.heat t (x - y)) * Real.exp (p.2 y) ∧
      D p = ∫ y,
        ((∫ x, φ x * GreensCDRP.heat t (x - y)) - φ y) * Real.exp (p.2 y) := by
    filter_upwards [hpath] with p hp
    obtain ⟨hheat, _, h0i, hHi, _, _, _, _, _⟩ := hp
    change Integrable (fun x => φ x * H p x) at hHi
    let F := fun v : ℝ × ℝ =>
      φ v.1 * GreensCDRP.heat t (v.1 - v.2) * Real.exp (p.2 v.2)
    have hFm : Measurable F := by
      exact ((φ.continuous.measurable.comp measurable_fst).mul
        (GreensCDRP.measurable_heat.comp (show Measurable
          (fun v : ℝ × ℝ => (t, v.1 - v.2)) from by fun_prop))).mul
        (p.2.continuous.measurable.comp measurable_snd).exp
    have hFpos (x y : ℝ) : 0 ≤ F (x, y) :=
      mul_nonneg (mul_nonneg (hφpos x).le
        (GreensCDRP.HeatKernel.heat_nonneg t (x - y))) (Real.exp_nonneg _)
    -- Positivity makes the iterated norm integral the already integrable heat mass.
    have hnorm (x : ℝ) : (∫ y, ‖F (x, y)‖) = φ x * H p x := by
      have he (y : ℝ) : ‖F (x, y)‖ = F (x, y) := Real.norm_of_nonneg (hFpos x y)
      rw [integral_congr_ae (ae_of_all _ he)]
      simp only [F, mul_assoc, integral_const_mul, H]
    have hFi : Integrable F (volume.prod volume) := by
      apply (integrable_prod_iff hFm.aestronglyMeasurable).mpr
      refine ⟨ae_of_all _ fun x => ?_, ?_⟩
      · simpa only [F, mul_assoc] using (hheat x).const_mul (φ x)
      · simpa only [hnorm] using hHi
    -- Both ordinary Lebesgue integrals exist before interchanging their order.
    have hswap : (∫ x, φ x * H p x) =
        ∫ y, (∫ x, φ x * GreensCDRP.heat t (x - y)) * Real.exp (p.2 y) := by
      calc
        _ = ∫ x, ∫ y, F (x, y) := by
          simp only [F, mul_assoc, integral_const_mul, H]
        _ = ∫ y, ∫ x, F (x, y) := integral_integral_swap hFi
        _ = _ := by simp only [F, integral_mul_const]
    have hPi : Integrable (fun y =>
        (∫ x, φ x * GreensCDRP.heat t (x - y)) * Real.exp (p.2 y)) := by
      simpa only [F, integral_mul_const] using hFi.integral_prod_right
    have hdiff : Integrable (fun y =>
        ((∫ x, φ x * GreensCDRP.heat t (x - y)) - φ y) * Real.exp (p.2 y)) := by
      have hi : Integrable (fun y =>
          (∫ x, φ x * GreensCDRP.heat t (x - y)) * Real.exp (p.2 y) -
            φ y * Real.exp (p.2 y)) := hPi.sub h0i
      simpa only [sub_mul] using hi
    refine ⟨hFi, hPi, hdiff, hswap, ?_⟩
    change (∫ x, φ x * (H p x - Real.exp (p.2 x))) = _
    simp_rw [mul_sub, sub_mul]
    rw [integral_sub hHi h0i, integral_sub hPi h0i, hswap]
  exact ⟨hDi, hDi.congr (hresult.mono (fun _ hp => hp.2.2.2.2)), hresult⟩

end KPZErgodicity

end
