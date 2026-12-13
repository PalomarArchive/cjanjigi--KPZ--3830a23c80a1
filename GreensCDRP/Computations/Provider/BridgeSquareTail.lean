module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import GreensCDRP.Computations.Provider.HeatSquareIntegral
import GreensCDRP.Analysis.ArcsinIntegral
import Mathlib.Tactic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# CDRP bridge-square tail integral

The Gaussian product integral reduces `lem:int4bd` to an arcsine evaluation.
The double-angle identity and the chord bound for convex arcsine control the tail.
-/

@[expose] public section

namespace GreensCDRP.Provider

open MeasureTheory

private lemma tail_arcsin_bound (t h : ℝ) (ht : 0 < t) (hh : 0 < h) :
    Real.pi / 2 - Real.arcsin (1 - 2 * h / (t + h)) ≤
      Real.pi * Real.sqrt (h / (t + h)) := by
  let s := t + h
  have hs : 0 < s := by dsimp [s]; linarith
  have hu : 0 ≤ h / s := (div_pos hh hs).le
  have hu1 : h / s ≤ 1 := (div_le_one hs).2 (by dsimp [s]; linarith)
  let v := Real.sqrt (h / s)
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hv1 : v ≤ 1 := Real.sqrt_le_one.mpr hu1
  -- The double-angle formula identifies arccos with twice the arcsine of the root.
  have hdoubleAngle : Real.arccos (1 - 2 * h / s) = 2 * Real.arcsin v := by
    apply Real.arccos_eq_of_eq_cos
      (mul_nonneg (by norm_num) (Real.arcsin_nonneg.mpr hv0))
      (by linarith only [Real.arcsin_le_pi_div_two v])
    rw [Real.cos_two_mul_eq_one_sub,
      Real.sin_arcsin (by linarith only [hv0]) hv1]
    dsimp [v]
    rw [Real.sq_sqrt hu]
    ring
  -- The derivative is increasing on (0,1), so arcsine is convex on [0,1].
  have hconvex : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) Real.arcsin := by
    apply MonotoneOn.convexOn_of_deriv (convex_Icc 0 1)
      Real.continuous_arcsin.continuousOn
    · rw [interior_Icc]
      intro w hw
      exact (Real.hasDerivAt_arcsin (by linarith only [hw.1])
        (ne_of_lt hw.2)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro a ha b hb hab
      rw [Real.deriv_arcsin]
      apply one_div_le_one_div_of_le
      · exact Real.sqrt_pos.mpr (by nlinarith only [hb.1, hb.2])
      · apply Real.sqrt_le_sqrt
        nlinarith only [ha.1, hab]
  -- Convexity puts arcsine below the chord joining its values at zero and one.
  have hchord : Real.arcsin v ≤ (Real.pi / 2) * v := by
    have h := hconvex.2 (show (0 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
      (show (1 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
      (sub_nonneg.mpr hv1) hv0 (sub_add_cancel 1 v)
    rw [mul_comm (Real.pi / 2) v]
    simpa only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.arcsin_zero,
      Real.arcsin_one, add_zero] using h
  rw [← Real.arccos_eq_pi_div_two_sub_arcsin, hdoubleAngle]
  change 2 * Real.arcsin v ≤ Real.pi * v
  linarith only [hchord]

/-- The CDRP bridge-square tail in `lem:int4bd` is integrable, has the arcsine
evaluation, and is bounded by `4 * sqrt h`. -/
theorem integral_bridge_sq_over_terminal_time_interval :
    ∀ t h : ℝ, 0 < t → 0 < h → ∀ x : ℝ,
      (∀ r ∈ Set.Ioo t (t + h),
        Integrable (fun z : ℝ =>
          heat (t + h - r) (x - z) ^ 2 * heat r z ^ 2 / heat (t + h) x ^ 2)) ∧
      IntegrableOn
        (fun r : ℝ => ∫ z : ℝ,
          heat (t + h - r) (x - z) ^ 2 * heat r z ^ 2 / heat (t + h) x ^ 2)
        (Set.Ioo t (t + h)) ∧
      (∫ r in Set.Ioo t (t + h), ∫ z : ℝ,
          heat (t + h - r) (x - z) ^ 2 * heat r z ^ 2 / heat (t + h) x ^ 2) =
        Real.sqrt (t + h) / (2 * Real.sqrt Real.pi) *
          (Real.pi / 2 - Real.arcsin (1 - 2 * h / (t + h))) ∧
      Real.sqrt (t + h) / (2 * Real.sqrt Real.pi) *
          (Real.pi / 2 - Real.arcsin (1 - 2 * h / (t + h))) ≤
        4 * Real.sqrt h := by
  intro t h ht hh x
  let s : ℝ := t + h
  have hs : 0 < s := by dsimp [s]; linarith
  have hts : t < s := by dsimp [s]; linarith
  let c : ℝ := Real.sqrt s / (2 * Real.sqrt Real.pi)
  -- Apply the spatial Gaussian product evaluation from `lem:int2`.
  have hpoint : ∀ r ∈ Set.Ioo t s,
      (∫ z : ℝ,
        heat (t + h - r) (x - z) ^ 2 * heat r z ^ 2 / heat (t + h) x ^ 2) =
        c * (1 / Real.sqrt (r * (s - r))) := by
    intro r hr
    have hrs : r ∈ Set.Ioo 0 s := ⟨lt_trans ht hr.1, hr.2⟩
    rw [GreensCDRP.Provider.integral_heat_sq_mul_heat_sq_div_heat_sq s hs x r,
      Set.indicator_of_mem hrs, mul_one]
    have hsqrt : Real.sqrt (Real.pi * (s - r) * r) =
        Real.sqrt Real.pi * Real.sqrt (r * (s - r)) := by
      rw [show Real.pi * (s - r) * r = Real.pi * (r * (s - r)) by ring,
        Real.sqrt_mul Real.pi_nonneg]
    rw [hsqrt]
    dsimp [c]
    have hp : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.2 Real.pi_pos)
    have hq : Real.sqrt (r * (s - r)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.2 (mul_pos (lt_trans ht hr.1) (sub_pos.mpr hr.2)))
    field_simp [hp, hq]
  constructor
  · intro r hr
    apply Integrable.of_integral_ne_zero
    rw [GreensCDRP.Provider.integral_heat_sq_mul_heat_sq_div_heat_sq s hs x r,
      Set.indicator_of_mem (show r ∈ Set.Ioo 0 s from ⟨lt_trans ht hr.1, hr.2⟩)]
    have hsr : 0 < s - r := sub_pos.mpr hr.2
    have hprod : 0 < Real.pi * (s - r) * r :=
      mul_pos (mul_pos Real.pi_pos hsr) (lt_trans ht hr.1)
    apply ne_of_gt
    rw [mul_one]
    exact div_pos (Real.sqrt_pos.2 hs)
      (mul_pos (by norm_num) (Real.sqrt_pos.2 hprod))
  constructor
  · have hscaled : IntegrableOn
        (fun r => c * (1 / Real.sqrt (r * (s - r)))) (Set.Ioo t s) := by
      exact (GreensCDRP.Analysis.arcsinKernel_integrableOn s hs).mono_set
        (Set.Ioo_subset_Ioo_left ht.le) |>.const_mul c
    have hEq : Set.EqOn
        (fun r : ℝ => ∫ z : ℝ,
          heat (t + h - r) (x - z) ^ 2 * heat r z ^ 2 / heat (t + h) x ^ 2)
        (fun r => c * (1 / Real.sqrt (r * (s - r)))) (Set.Ioo t s) := by
      intro r hr
      exact hpoint r hr
    exact (integrableOn_congr_fun hEq measurableSet_Ioo).mpr hscaled
  constructor
  · calc
      (∫ r in Set.Ioo t s, ∫ z : ℝ,
          heat (t + h - r) (x - z) ^ 2 * heat r z ^ 2 / heat (t + h) x ^ 2) =
          ∫ r in Set.Ioo t s, c * (1 / Real.sqrt (r * (s - r))) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        exact hpoint r hr
      _ = c * (Real.arcsin (2 * h / s - 1) + Real.pi / 2) := by
        -- Reflect the tail to a head interval and use its arcsine primitive.
        rw [MeasureTheory.integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hts.le]
        have hcomp : (fun r : ℝ => 1 / Real.sqrt (r * (s - r))) =
            (fun r => (fun q : ℝ => 1 / Real.sqrt (q * (s - q))) (s - r)) := by
          funext r
          congr 2
          ring
        rw [hcomp]
        have hsub := intervalIntegral.integral_comp_sub_left
          (f := fun q : ℝ => 1 / Real.sqrt (q * (s - q)))
          (a := t) (b := s) s
        rw [hsub]
        simp only [sub_self]
        rw [show s - t = h by dsimp [s]; ring,
          intervalIntegral.integral_of_le hh.le, integral_Ioc_eq_integral_Ioo,
          GreensCDRP.Analysis.integral_arcsinKernel_le s h hh
            (by dsimp [s]; linarith)]
      _ = Real.sqrt (t + h) / (2 * Real.sqrt Real.pi) *
          (Real.pi / 2 - Real.arcsin (1 - 2 * h / (t + h))) := by
        dsimp [c, s]
        congr 1
        have harg : 2 * h / (t + h) - 1 = -(1 - 2 * h / (t + h)) := by ring
        rw [harg, Real.arcsin_neg]
        ring
  · -- Apply the arcsine chord estimate and simplify the square-root coefficient.
    have hq := tail_arcsin_bound t h ht hh
    have hcoef : 0 ≤ Real.sqrt (t + h) / (2 * Real.sqrt Real.pi) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hq hcoef
    have hsqrt_ratio : Real.sqrt (t + h) * Real.sqrt (h / (t + h)) = Real.sqrt h := by
      rw [← Real.sqrt_mul (add_nonneg ht.le hh.le)]
      field_simp [ne_of_gt (add_pos ht hh)]
    have hconst : Real.pi / (2 * Real.sqrt Real.pi) ≤ 4 := by
      have hroot_low : 1 ≤ Real.sqrt Real.pi := by
        nlinarith [Real.sq_sqrt Real.pi_nonneg, Real.pi_gt_three,
          Real.sqrt_nonneg Real.pi]
      rw [div_le_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.2 Real.pi_pos))]
      nlinarith [Real.pi_lt_four, hroot_low]
    calc
      Real.sqrt (t + h) / (2 * Real.sqrt Real.pi) *
          (Real.pi / 2 - Real.arcsin (1 - 2 * h / (t + h))) ≤
          Real.sqrt (t + h) / (2 * Real.sqrt Real.pi) *
            (Real.pi * Real.sqrt (h / (t + h))) := hmul
      _ = (Real.pi / (2 * Real.sqrt Real.pi)) * Real.sqrt h := by
        rw [show Real.sqrt (t + h) / (2 * Real.sqrt Real.pi) *
          (Real.pi * Real.sqrt (h / (t + h))) =
          (Real.pi / (2 * Real.sqrt Real.pi)) *
            (Real.sqrt (t + h) * Real.sqrt (h / (t + h))) by ring, hsqrt_ratio]
      _ ≤ 4 * Real.sqrt h := mul_le_mul_of_nonneg_right hconst (Real.sqrt_nonneg h)

end GreensCDRP.Provider

end
