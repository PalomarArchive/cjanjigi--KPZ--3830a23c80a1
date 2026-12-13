module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.MeasureTheory.Integral.Prod
public import KPZInvariance.Moments.SuperpositionInverseAux
public import GreensCDRP.GaussianAdapters.HeatKernel

@[expose] public section

/-! # Elementary estimates for the stationary mean calculation

The logarithm estimates below are general real analysis. They implement the
short-time logarithm remainder in `SHE`, lane B step 4, with the repair in
laneB-repairs item 1. The integral representation includes its integrability.
-/

open MeasureTheory Set
open scoped Interval NNReal ENNReal

namespace KPZErgodicity.StationaryMean

/-- Equality in distribution is preserved after adjoining an independent
unchanged second coordinate; `lm:stat`, the Brownian-start product law. -/
theorem identDistrib_prod_snd
    {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace E]
    (μ : Measure Ω) [SFinite μ] (ν : Measure Ξ) [SFinite ν]
    (X Y : Ω → E) (hX : Measurable X) (hY : Measurable Y)
    (hlaw : ProbabilityTheory.IdentDistrib X Y μ μ) :
    ProbabilityTheory.IdentDistrib (fun p : Ω × Ξ => (X p.1, p.2))
      (fun p : Ω × Ξ => (Y p.1, p.2)) (μ.prod ν) (μ.prod ν) := by
  refine ⟨((hX.comp measurable_fst).prodMk measurable_snd).aemeasurable,
    ((hY.comp measurable_fst).prodMk measurable_snd).aemeasurable, ?_⟩
  change Measure.map (Prod.map X id) (μ.prod ν) = Measure.map (Prod.map Y id) (μ.prod ν)
  rw [← Measure.map_prod_map μ ν hX measurable_id,
    ← Measure.map_prod_map μ ν hY measurable_id, hlaw.map_eq]

/-- A two-sided exponential weight is integrable at every positive decay
rate; the spatial envelope used for the tested mass in `SHE`. -/
theorem integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => Real.exp (-a * |x|)) := by
  -- Each half-line is the usual one-sided exponential integral.
  have hleft : IntegrableOn (fun x : ℝ => Real.exp (-a * |x|)) (Iic 0) := by
    apply (integrableOn_exp_mul_Iic ha 0).congr_fun _ measurableSet_Iic
    intro x hx
    change Real.exp (a * x) = Real.exp (-a * |x|)
    rw [abs_of_nonpos hx]
    congr 1
    ring
  have hright : IntegrableOn (fun x : ℝ => Real.exp (-a * |x|)) (Ioi 0) := by
    apply (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).congr_fun _ measurableSet_Ioi
    intro x hx
    change Real.exp (-a * x) = Real.exp (-a * |x|)
    rw [abs_of_pos hx]
  have huniv : Iic (0 : ℝ) ∪ Ioi 0 = univ := by
    ext x
    simp only [mem_union, mem_Iic, mem_Ioi, mem_univ, iff_true]
    exact le_or_gt x 0
  exact integrableOn_univ.mp (huniv ▸ integrableOn_union.mpr ⟨hleft, hright⟩)

/-- Exponential test decay absorbs a smaller linear envelope of a continuous
height; the pathwise tested-mass estimate in `SHE`, stationary calibration. -/
theorem integrable_test_mul_exp_of_linear_envelope
    (φ B : C(ℝ, ℝ)) (a b C A : ℝ) (hab : b < a)
    (hφ : ∀ x, |φ x| ≤ C * Real.exp (-a * |x|))
    (hB : ∀ x, B x ≤ A + b * |x|) :
    Integrable (fun x => φ x * Real.exp (B x)) := by
  -- Combine the two exponentials before applying the spatial envelope.
  apply ((integrable_exp_neg_mul_abs (sub_pos.mpr hab)).const_mul
    (C * Real.exp A)).mono' (by fun_prop)
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    |φ x| * Real.exp (B x) ≤ C * Real.exp (-a * |x|) * Real.exp (B x) :=
      mul_le_mul_of_nonneg_right (hφ x) (Real.exp_nonneg _)
    _ = C * Real.exp (-a * |x| + B x) := by rw [Real.exp_add]; ring
    _ ≤ C * Real.exp (A - (a - b) * |x|) := by
      have hC : 0 ≤ C := by
        have h0 := (abs_nonneg (φ 0)).trans (hφ 0)
        simpa only [abs_zero, mul_zero, Real.exp_zero, mul_one] using h0
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hC
      linarith only [hB x]
    _ = C * Real.exp A * Real.exp (-(a - b) * |x|) := by
      rw [show A - (a - b) * |x| = A + (-(a - b) * |x|) by ring,
        Real.exp_add]
      ring

/-- The exact second-order logarithm remainder is an integrable interval
integral on the positive half-line; `SHE`, stationary calibration. -/
theorem log_sub_add_sq_eq_integral {q : ℝ} (hq : 0 < q) :
    IntervalIntegrable (fun u : ℝ => (u - 1) ^ 2 / u) volume 1 q ∧
      Real.log q - (q - 1) + (q - 1) ^ 2 / 2 =
        ∫ u in (1 : ℝ)..q, (u - 1) ^ 2 / u := by
  -- The segment stays inside the domain of the logarithm.
  have hpos (u : ℝ) (hu : u ∈ uIcc (1 : ℝ) q) : 0 < u :=
    (lt_min zero_lt_one hq).trans_le hu.1
  have hint : IntervalIntegrable (fun u : ℝ => (u - 1) ^ 2 / u) volume 1 q :=
    (ContinuousOn.div (by fun_prop) continuousOn_id
      (fun u hu => (hpos u hu).ne')).intervalIntegrable
  -- Differentiate the remainder, then apply the fundamental theorem of calculus.
  have hderiv (u : ℝ) (hu : u ∈ uIcc (1 : ℝ) q) :
      HasDerivAt (fun v : ℝ => Real.log v - (v - 1) + (v - 1) ^ 2 / 2)
        ((u - 1) ^ 2 / u) u := by
    have hd := ((Real.hasDerivAt_log (hpos u hu).ne').sub
      ((hasDerivAt_id u).sub_const 1)).add
      ((((hasDerivAt_id u).sub_const 1).pow 2).div_const 2)
    convert hd using 1
    · rfl
    · dsimp only [id_eq]
      field_simp [(hpos u hu).ne']
      ring
  refine ⟨hint, ?_⟩
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simpa only [Real.log_one, sub_self, zero_pow (by decide : 2 ≠ 0),
    zero_div, sub_zero, add_zero] using hFTC.symm

/-- The second-order logarithm remainder has a cubic bound with one inverse
factor, as used in the repaired short-time expansion of `SHE`. -/
theorem abs_log_sub_add_sq_le {q : ℝ} (hq : 0 < q) :
    |Real.log q - (q - 1) + (q - 1) ^ 2 / 2| ≤
      |q - 1| ^ 3 * (1 + q⁻¹) / 3 := by
  obtain ⟨hint, heq⟩ := log_sub_add_sq_eq_integral hq
  -- Bound the reciprocal throughout the same segment by its endpoint values.
  have hinv (u : ℝ) (hu : u ∈ uIcc (1 : ℝ) q) : u⁻¹ ≤ 1 + q⁻¹ := by
    by_cases h1q : 1 ≤ q
    · have hu1 : 1 ≤ u := by simpa only [min_eq_left h1q] using hu.1
      have hi : u⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ hu1
      exact hi.trans (le_add_of_nonneg_right (inv_nonneg.mpr hq.le))
    · have hqu : q ≤ u := by
        simpa only [min_eq_right (le_of_not_ge h1q)] using hu.1
      exact (inv_anti₀ hq hqu).trans (le_add_of_nonneg_left zero_le_one)
  have hpoly : IntegrableOn (fun u : ℝ => |u - 1| ^ 2) (uIoc 1 q) :=
    ((show Continuous (fun u : ℝ => |u - 1| ^ 2) by fun_prop).intervalIntegrable 1 q).def'
  -- Integrate the polynomial majorant on the unoriented interval.
  calc
    |Real.log q - (q - 1) + (q - 1) ^ 2 / 2| =
        ‖∫ u in (1 : ℝ)..q, (u - 1) ^ 2 / u‖ := by rw [heq, Real.norm_eq_abs]
    _ ≤ ∫ u in uIoc (1 : ℝ) q, ‖(u - 1) ^ 2 / u‖ :=
      intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ ≤ ∫ u in uIoc (1 : ℝ) q, (1 + q⁻¹) * |u - 1| ^ 2 := by
      apply integral_mono_ae hint.def'.norm (hpoly.const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
      have hucc : u ∈ uIcc (1 : ℝ) q := uIoc_subset_uIcc hu
      have hupos : 0 < u := (lt_min zero_lt_one hq).trans_le hucc.1
      rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos hupos]
      calc
        |u - 1| ^ 2 / u = u⁻¹ * |u - 1| ^ 2 := by ring
        _ ≤ (1 + q⁻¹) * |u - 1| ^ 2 :=
          mul_le_mul_of_nonneg_right (hinv u hucc) (sq_nonneg _)
    _ = (1 + q⁻¹) * (|q - 1| ^ 3 / 3) := by
      rw [integral_const_mul, integral_pow_abs_sub_uIoc]
      norm_num
    _ = |q - 1| ^ 3 * (1 + q⁻¹) / 3 := by ring

/-- Integrable cubic and inverse-weighted cubic errors control the expected
logarithm remainder; `SHE`, repaired short-time expansion. This statement is
general and does not assume independence of the two factors. -/
theorem integrable_log_remainder_of_integrable_cube_mul_inv
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Q : Ω → ℝ)
    (hQ : AEMeasurable Q μ) (hpos : ∀ᵐ p ∂μ, 0 < Q p)
    (hcube : Integrable (fun p => |Q p - 1| ^ 3) μ)
    (hinv : Integrable (fun p => |Q p - 1| ^ 3 * (Q p)⁻¹) μ) :
    Integrable (fun p => Real.log (Q p) - (Q p - 1) + (Q p - 1) ^ 2 / 2) μ ∧
      |∫ p, Real.log (Q p) - (Q p - 1) + (Q p - 1) ^ 2 / 2 ∂μ| ≤
        ((∫ p, |Q p - 1| ^ 3 ∂μ) +
          (∫ p, |Q p - 1| ^ 3 * (Q p)⁻¹ ∂μ)) / 3 := by
  -- The same integrable majorant works for integrability and expectation.
  have hdom := (hcube.add hinv).div_const 3
  have hbound : ∀ᵐ p ∂μ,
      ‖Real.log (Q p) - (Q p - 1) + (Q p - 1) ^ 2 / 2‖ ≤
        (|Q p - 1| ^ 3 + |Q p - 1| ^ 3 * (Q p)⁻¹) / 3 := by
    filter_upwards [hpos] with p hp
    rw [Real.norm_eq_abs]
    calc
      |Real.log (Q p) - (Q p - 1) + (Q p - 1) ^ 2 / 2| ≤
          |Q p - 1| ^ 3 * (1 + (Q p)⁻¹) / 3 := abs_log_sub_add_sq_le hp
      _ = _ := by ring
  have hmeas : AEStronglyMeasurable
      (fun p => Real.log (Q p) - (Q p - 1) + (Q p - 1) ^ 2 / 2) μ :=
    ((hQ.log.sub (hQ.sub_const 1)).add
      (((hQ.sub_const 1).pow_const 2).div_const 2)).aestronglyMeasurable
  refine ⟨hdom.mono' hmeas hbound, ?_⟩
  have hi := norm_integral_le_of_norm_le hdom hbound
  rw [Real.norm_eq_abs, integral_div] at hi
  simp only [Pi.add_apply] at hi
  rw [integral_add hcube hinv] at hi
  exact hi

/-- Jensen for positive averages at positive convex or negative exponents;
the heat-average moment step in `SHE`, stationary calibration. -/
theorem integral_rpow_le_of_sign
    {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (f : α → ℝ) (q : ℝ) (hq : q < 0 ∨ 1 ≤ q)
    (hf : Integrable f ν) (hpos : ∀ᵐ x ∂ν, 0 < f x)
    (hm : 0 < ∫ x, f x ∂ν) (hpow : Integrable (fun x => f x ^ q) ν) :
    (∫ x, f x ∂ν) ^ q ≤ ∫ x, f x ^ q ∂ν := by
  rcases hq with hneg | hge
  · -- Reuse the supporting-line form of inverse Jensen.
    have hi : Integrable (fun x => f x ^ (- -q)) ν := by
      simpa only [neg_neg] using hpow
    simpa only [neg_neg] using KPZInvariance.SuperpositionInverseAux.inverse_jensen
      ν f (-q) (neg_pos.mpr hneg) hf hpos hm hi
  · -- Positive powers are continuous and convex on the closed half-line.
    exact (convexOn_rpow hge).map_integral_le
      (Real.continuous_rpow_const (zero_le_one.trans hge)).continuousOn isClosed_Ici
      (hpos.mono fun _ h => h.le) hf hpow

/-- Integrable powers of a positive random probability mixture are bounded
by the mixed powers; Jensen and Fubini in the moment step of `SHE`. -/
theorem integrable_rpow_mixture
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) [SFinite μ] (ν : Measure α) [IsProbabilityMeasure ν]
    (F : Ω × α → ℝ) (Y : Ω → ℝ) (hY : AEMeasurable Y μ)
    (q : ℝ) (hq : q < 0 ∨ 1 ≤ q)
    (hmean : ∀ᵐ p ∂μ, Integrable (fun x => F (p, x)) ν ∧
      0 < Y p ∧ Y p = ∫ x, F (p, x) ∂ν)
    (hpos : ∀ᵐ p ∂μ, ∀ᵐ x ∂ν, 0 < F (p, x))
    (hpow : Integrable (fun v => F v ^ q) (μ.prod ν)) :
    Integrable (fun p => Y p ^ q) μ ∧
      (∫ p, Y p ^ q ∂μ) ≤ ∫ p, (∫ x, F (p, x) ^ q ∂ν) ∂μ := by
  -- Almost every section has both integrability conditions required by Jensen.
  have hbound : ∀ᵐ p ∂μ, Y p ^ q ≤ ∫ x, F (p, x) ^ q ∂ν := by
    filter_upwards [hmean, hpos, hpow.prod_right_ae] with p hp hfp hi
    rw [hp.2.2]
    exact integral_rpow_le_of_sign ν _ q hq hp.1 hfp (hp.2.2 ▸ hp.2.1) hi
  have hnonneg : ∀ᵐ p ∂μ, 0 ≤ Y p ^ q :=
    hmean.mono fun _ hp => Real.rpow_nonneg hp.2.1.le _
  have hi : Integrable (fun p => Y p ^ q) μ := by
    apply hpow.integral_prod_left.mono' (hY.pow_const q).aestronglyMeasurable
    filter_upwards [hbound, hnonneg] with p hp hn
    simpa only [Real.norm_eq_abs, abs_of_nonneg hn] using hp
  exact ⟨hi, integral_mono_ae hi hpow.integral_prod_left hbound⟩

/-- The Gaussian exponential envelope is uniform over bounded variances;
the deterministic heat-average bound in `SHE`, stationary calibration. -/
theorem gaussian_integral_exp_abs_le
    (x : ℝ) (t : ℝ≥0) (T b : ℝ) (ht : (t : ℝ) ≤ T) (hb : 0 ≤ b) :
    Integrable (fun y : ℝ => Real.exp (b * |y|)) (ProbabilityTheory.gaussianReal x t) ∧
      (∫ y, Real.exp (b * |y|) ∂ProbabilityTheory.gaussianReal x t) ≤
        (2 * Real.exp (T * b ^ 2 / 2)) * Real.exp (b * |x|) := by
  have hp := ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := x) (v := t) b
  have hn := ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := x) (v := t) (-b)
  have hi := ProbabilityTheory.integrable_exp_mul_abs hp hn
  have hmgf (c : ℝ) : (∫ y : ℝ, Real.exp (c * y) ∂ProbabilityTheory.gaussianReal x t) =
      Real.exp (x * c + (t : ℝ) * c ^ 2 / 2) := by
    exact congrFun (ProbabilityTheory.mgf_fun_id_gaussianReal (μ := x) (v := t)) c
  refine ⟨hi, ?_⟩
  -- Both signed exponential moments share the same envelope.
  have hvar := mul_le_mul_of_nonneg_right ht (sq_nonneg b)
  have hx := mul_le_mul_of_nonneg_left (le_abs_self x) hb
  have hnx := mul_le_mul_of_nonneg_left (neg_le_abs x) hb
  calc
    (∫ y, Real.exp (b * |y|) ∂ProbabilityTheory.gaussianReal x t) ≤
        ∫ y, (Real.exp (b * y) + Real.exp (-b * y)) ∂ProbabilityTheory.gaussianReal x t := by
      apply integral_mono hi (hp.add hn)
      intro y
      change Real.exp (b * |y|) ≤ Real.exp (b * y) + Real.exp (-b * y)
      rcases le_total 0 y with hy | hy
      · rw [abs_of_nonneg hy]
        exact le_add_of_nonneg_right (Real.exp_nonneg _)
      · rw [abs_of_nonpos hy, mul_neg, neg_mul]
        exact le_add_of_nonneg_left (Real.exp_nonneg _)
    _ = Real.exp (x * b + (t : ℝ) * b ^ 2 / 2) +
        Real.exp (x * (-b) + (t : ℝ) * b ^ 2 / 2) := by
      rw [integral_add hp hn, hmgf b, hmgf (-b), neg_sq]
    _ ≤ Real.exp (b * |x| + T * b ^ 2 / 2) +
        Real.exp (b * |x| + T * b ^ 2 / 2) := by
      apply add_le_add <;> apply Real.exp_le_exp.mpr
      · linarith only [hx, hvar]
      · linarith only [hnx, hvar]
    _ = (2 * Real.exp (T * b ^ 2 / 2)) * Real.exp (b * |x|) := by
      rw [Real.exp_add]
      ring

/-- Squaring the diffusivity-one-half heat kernel halves its variance and
produces the inverse-square-root prefactor; `SHE`, the repaired Walsh
integrand estimate in the stationary calibration. -/
theorem heat_sq_eq_half_time (h z : ℝ) (hh : 0 < h) :
    GreensCDRP.heat h z ^ 2 = (2 * Real.sqrt (Real.pi * h))⁻¹ *
      GreensCDRP.heat (h / 2) z := by
  have hph : 0 < Real.pi * h := mul_pos Real.pi_pos hh
  have htwo : 0 < 2 * Real.pi * h := mul_pos (mul_pos two_pos Real.pi_pos) hh
  have hroot := Real.sq_sqrt hph.le
  have hroot2 := Real.sq_sqrt htwo.le
  have hscale : (Real.sqrt (2 * Real.pi * h))⁻¹ ^ 2 =
      (2 * Real.sqrt (Real.pi * h))⁻¹ * (Real.sqrt (Real.pi * h))⁻¹ := by
    field_simp [(Real.sqrt_pos.mpr hph).ne', (Real.sqrt_pos.mpr htwo).ne']
    nlinarith only [hroot, hroot2]
  -- The Gaussian exponents agree after the variance is halved.
  rw [GreensCDRP.HeatKernel.heat_eq_of_pos hh,
    GreensCDRP.HeatKernel.heat_eq_of_pos (half_pos hh), mul_pow,
    ← Real.exp_nat_mul, hscale]
  rw [show 2 * Real.pi * (h / 2) = Real.pi * h by ring]
  have hexp : (2 : ℝ) * (-(z ^ 2) / (2 * h)) = -(z ^ 2) / (2 * (h / 2)) := by
    field_simp
  norm_num only [Nat.cast_ofNat]
  rw [hexp]
  ring

/-- The inverse-square-root time singularity is integrable and has mass
twice the square root of the duration; `SHE`, the terminal Walsh L² bound. -/
theorem integral_inv_sqrt_gap (t : ℝ) (ht : 0 < t) :
    IntegrableOn (fun s => (Real.sqrt (t - s))⁻¹) (Ioo 0 t) ∧
      (∫ s in Ioo 0 t, (Real.sqrt (t - s))⁻¹) = 2 * Real.sqrt t := by
  have hp : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hcomp : IntervalIntegrable (fun s : ℝ => (t - s) ^ (-(1 / 2 : ℝ))) volume 0 t := by
    simpa only [sub_self, sub_zero] using (hp.comp_sub_left t).symm
  have heq : EqOn (fun s : ℝ => (Real.sqrt (t - s))⁻¹)
      (fun s => (t - s) ^ (-(1 / 2 : ℝ))) (Ioo 0 t) := by
    intro s hs
    change (Real.sqrt (t - s))⁻¹ = (t - s) ^ (-(1 / 2 : ℝ))
    rw [Real.rpow_neg (sub_pos.mpr hs.2).le, ← Real.sqrt_eq_rpow]
  have hi : IntegrableOn (fun s : ℝ => (t - s) ^ (-(1 / 2 : ℝ))) (Ioo 0 t) :=
    hcomp.def'.mono_set (Ioo_subset_Ioc_self.trans (by rw [uIoc_of_le ht.le]))
  refine ⟨hi.congr_fun (fun s hs => (heq hs).symm) measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo heq,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le]
  have hsub : (∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ))) =
      ∫ u in (0 : ℝ)..t, u ^ (-(1 / 2 : ℝ)) := by
    simpa only [sub_self, sub_zero] using (intervalIntegral.integral_comp_sub_left
      (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (a := 0) (b := t) t)
  rw [hsub, integral_rpow (Or.inl (by norm_num : -1 < (-(1 / 2 : ℝ))))]
  norm_num [← Real.sqrt_eq_rpow]
  ring

end KPZErgodicity.StationaryMean

end
