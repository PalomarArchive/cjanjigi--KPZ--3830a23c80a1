module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

/-!
# Squared heat-kernel bridge density

Complete the square and integrate the Gaussian bridge density (`lem:int2`).
-/

public section

namespace GreensCDRP.Provider

private lemma heat_sq_pos (u y : ℝ) (hu : 0 < u) :
    heat u y ^ 2 = (2 * Real.pi * u)⁻¹ * Real.exp (-(y ^ 2) / u) := by
  have hnonneg : 0 ≤ 2 * Real.pi * u := by positivity
  have he : (2 : ℝ) * (-(y ^ 2) / (2 * u)) = -(y ^ 2) / u := by ring
  rw [heat, Set.indicator_of_mem (show u ∈ Set.Ioi 0 from hu), mul_one]
  simp only [mul_pow, inv_pow,
    Real.sq_sqrt hnonneg, ← Real.exp_nat_mul]
  norm_num only [Nat.cast_ofNat]
  rw [he]

private lemma heat_zero (u y : ℝ) (hu : ¬ 0 < u) : heat u y = 0 := by
  simp [heat, Set.indicator, hu]

private lemma heat_ratio (t r x z : ℝ) (hr : 0 < r) (hrt : r < t) :
    heat (t - r) (x - z) ^ 2 * heat r z ^ 2 / heat t x ^ 2 =
      t / (2 * Real.pi * (t - r) * r) *
        Real.exp (-(t / ((t - r) * r)) * (z - r * x / t) ^ 2) := by
  have ht : 0 < t := lt_trans hr hrt
  have htr : 0 < t - r := sub_pos.mpr hrt
  have ht0 := ne_of_gt ht
  have hr0 := ne_of_gt hr
  have htr0 := ne_of_gt htr
  have hp0 := ne_of_gt Real.pi_pos
  rw [heat_sq_pos (t-r) (x-z) htr, heat_sq_pos r z hr, heat_sq_pos t x ht]
  -- Complete the square in the Gaussian exponent.
  have he : Real.exp (-((x-z)^2) / (t-r)) * Real.exp (-(z^2) / r) /
      Real.exp (-(x^2) / t) =
      Real.exp (-(t / ((t-r)*r)) * (z-r*x/t)^2) := by
    rw [← Real.exp_add, ← Real.exp_sub]
    congr 1
    field_simp
    ring
  calc
    _ = t / (2 * Real.pi * (t-r) * r) *
        (Real.exp (-((x-z)^2) / (t-r)) * Real.exp (-(z^2) / r) /
          Real.exp (-(x^2) / t)) := by
      field_simp
    _ = _ := by rw [he]

private lemma gaussian_coefficient (t r : ℝ) (hr : 0 < r) (hrt : r < t) :
    t / (2 * Real.pi * (t-r) * r) * Real.sqrt (Real.pi / (t / ((t-r)*r))) =
      Real.sqrt t / (2 * Real.sqrt (Real.pi * (t-r) * r)) := by
  have ht : 0 < t := lt_trans hr hrt
  have htr : 0 < t-r := sub_pos.mpr hrt
  let a := Real.sqrt t
  let s := Real.sqrt (Real.pi * (t-r) * r)
  have ha : 0 < a := Real.sqrt_pos.2 ht
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hta : a^2 = t := Real.sq_sqrt ht.le
  have hss : s^2 = Real.pi * (t-r) * r := Real.sq_sqrt (by positivity)
  have hq : Real.pi / (t / ((t-r)*r)) = (s/a)^2 := by
    rw [div_pow, hss, hta]
    field_simp
  rw [hq, Real.sqrt_sq (div_pos hs ha).le]
  change t / (2 * Real.pi * (t-r) * r) * (s/a) = a / (2*s)
  have ha0 := ne_of_gt ha
  have hs0 := ne_of_gt hs
  have ht0 := ne_of_gt ht
  have hr0 := ne_of_gt hr
  have htr0 := ne_of_gt htr
  have hp0 := ne_of_gt Real.pi_pos
  field_simp
  nlinarith [hss, hta]

/-- Gaussian integration of the squared heat-kernel bridge density (`lem:int2`). -/
theorem integral_heat_sq_mul_heat_sq_div_heat_sq :
    ∀ t : ℝ, 0 < t → ∀ x r : ℝ,
      ∫ z : ℝ, heat (t - r) (x - z) ^ 2 * heat r z ^ 2 / heat t x ^ 2 =
        Real.sqrt t / (2 * Real.sqrt (Real.pi * (t - r) * r)) *
          Set.indicator (Set.Ioo 0 t) (fun _ => 1) r := by
  -- Evaluate the translated Gaussian inside the time interval; the complement vanishes.
  intro t ht x r
  by_cases hr : 0 < r
  · by_cases hrt : r < t
    · rw [Set.indicator_of_mem (show r ∈ Set.Ioo 0 t from ⟨hr, hrt⟩), mul_one]
      simp_rw [heat_ratio t r x _ hr hrt]
      rw [MeasureTheory.integral_const_mul]
      rw [MeasureTheory.integral_sub_right_eq_self
        (fun z : ℝ => Real.exp (-(t / ((t-r)*r)) * z^2)) (r*x/t)]
      rw [integral_gaussian]
      exact gaussian_coefficient t r hr hrt
    · have htr : ¬ 0 < t-r := by linarith
      simp only [heat_zero (t-r) (x-_) htr, zero_pow (by decide : 2 ≠ 0),
        zero_mul, zero_div, MeasureTheory.integral_zero]
      simp [Set.indicator, hrt]
  · simp only [heat_zero r _ hr, zero_pow (by decide : 2 ≠ 0),
      mul_zero, zero_div, MeasureTheory.integral_zero]
    simp [Set.indicator, hr]

end GreensCDRP.Provider

end
