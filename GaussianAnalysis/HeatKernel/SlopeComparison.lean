module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import GaussianAnalysis.HeatKernel.AsymmetricExponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Logarithmic slopes from a Gaussian sandwich

An exponential error of rate ε in the observation coordinate and errors of rate 2ε in the
two Gaussian input slopes give a total error of rate 3ε. At negative infinity division by
the observation coordinate reverses the comparisons. This implements the limit step in
arXiv:2208.11255v3, lines 1294–1307.
-/

public section

namespace GaussianAnalysis

open Filter MeasureTheory Topology
open scoped NNReal

private theorem log_gaussian_scale_div (A ε x z : ℝ) (hA : 0 < A) (hz : 0 < z) :
    Real.log (A * Real.exp (ε * |x|) * z) / x =
      Real.log A / x + Real.log z / x + ε * (|x| / x) := by
  rw [Real.log_mul (mul_ne_zero hA.ne' (Real.exp_ne_zero _)) hz.ne',
    Real.log_mul hA.ne' (Real.exp_ne_zero _), Real.log_exp, add_div, add_div]
  rw [mul_div_assoc]
  ring

theorem tendsto_log_div_of_two_sided_gaussian_bounds
    (v : ℝ≥0) (hv : v ≠ 0) (lm lp : ℝ) (g : ℝ → ℝ) (hg : ∀ x, 0 < g x)
    (hcmp : ∀ ε > 0, ∃ C > 0, ∀ x : ℝ,
      C⁻¹ * Real.exp (-ε * |x|) * (∫ y : ℝ, ProbabilityTheory.gaussianPDFReal 0 v (x - y) *
        Real.exp ((if y ≤ 0 then lm + 2 * ε else lp - 2 * ε) * y)) ≤ g x ∧
      g x ≤ C * Real.exp (ε * |x|) * (∫ y : ℝ, ProbabilityTheory.gaussianPDFReal 0 v (x - y) *
        Real.exp ((if y ≤ 0 then lm - 2 * ε else lp + 2 * ε) * y))) :
    Tendsto (fun x => Real.log (g x) / x) atBot (𝓝 lm) ∧
    Tendsto (fun x => Real.log (g x) / x) atTop (𝓝 lp) := by
  have hconst {l : Filter ℝ} (hi : Tendsto (fun x : ℝ => x⁻¹) l (𝓝 0)) (A : ℝ) :
      Tendsto (fun x : ℝ => Real.log A / x) l (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hi.const_mul (Real.log A)
  constructor
  · refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    let ε := δ / 6
    have hε : 0 < ε := by dsimp [ε]; positivity
    obtain ⟨C, hC, hCcmp⟩ := hcmp ε hε
    let L (x : ℝ) := ∫ y : ℝ, ProbabilityTheory.gaussianPDFReal 0 v (x - y) *
      Real.exp ((if y ≤ 0 then lm + 2 * ε else lp - 2 * ε) * y)
    let U (x : ℝ) := ∫ y : ℝ, ProbabilityTheory.gaussianPDFReal 0 v (x - y) *
      Real.exp ((if y ≤ 0 then lm - 2 * ε else lp + 2 * ε) * y)
    obtain ⟨hLp, _, hLlim⟩ :=
      tendsto_log_integral_gaussianPDFReal_sub_mul_two_sided_exp_div v hv (lm + 2 * ε) (lp - 2 * ε)
    obtain ⟨hUp, _, hUlim⟩ :=
      tendsto_log_integral_gaussianPDFReal_sub_mul_two_sided_exp_div v hv (lm - 2 * ε) (lp + 2 * ε)
    have hLo : Tendsto (fun x => Real.log C / x + Real.log (U x) / x - ε) atBot (𝓝 (lm - 3 * ε)) := by
      simpa only [zero_add, show lm - 2 * ε - ε = lm - 3 * ε by ring] using
        ((hconst tendsto_inv_atBot_zero C).add hUlim).sub_const ε
    have hHi : Tendsto (fun x => Real.log C⁻¹ / x + Real.log (L x) / x + ε) atBot (𝓝 (lm + 3 * ε)) := by
      simpa only [zero_add, show lm + 2 * ε + ε = lm + 3 * ε by ring] using
        ((hconst tendsto_inv_atBot_zero C⁻¹).add hLlim).add_const ε
    have hlo : lm - δ < lm - 3 * ε := by dsimp [ε]; linarith
    have hhi : lm + 3 * ε < lm + δ := by dsimp [ε]; linarith
    filter_upwards [eventually_lt_atBot (0 : ℝ), hLo.eventually_const_lt hlo, hHi.eventually_lt_const hhi]
      with x hx hxl hxu
    have hdiv : |x| / x = -1 := by rw [abs_of_neg hx, neg_div, div_self hx.ne]
    have hCL : C⁻¹ * Real.exp (-ε * |x|) * L x ≤ g x := (hCcmp x).1
    have hCU : g x ≤ C * Real.exp (ε * |x|) * U x := (hCcmp x).2
    have hleft : Real.log (C * Real.exp (ε * |x|) * U x) / x ≤ Real.log (g x) / x :=
      (div_le_div_right_of_neg hx).mpr (Real.log_le_log (hg x) hCU)
    have hright : Real.log (g x) / x ≤ Real.log (C⁻¹ * Real.exp (-ε * |x|) * L x) / x :=
      (div_le_div_right_of_neg hx).mpr (Real.log_le_log
        (mul_pos (mul_pos (inv_pos.mpr hC) (Real.exp_pos _)) (hLp x).2) hCL)
    rw [log_gaussian_scale_div C ε x (U x) hC (hUp x).2, hdiv] at hleft
    rw [log_gaussian_scale_div C⁻¹ (-ε) x (L x) (inv_pos.mpr hC) (hLp x).2, hdiv] at hright
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    let ε := δ / 6
    have hε : 0 < ε := by dsimp [ε]; positivity
    obtain ⟨C, hC, hCcmp⟩ := hcmp ε hε
    let L (x : ℝ) := ∫ y : ℝ, ProbabilityTheory.gaussianPDFReal 0 v (x - y) *
      Real.exp ((if y ≤ 0 then lm + 2 * ε else lp - 2 * ε) * y)
    let U (x : ℝ) := ∫ y : ℝ, ProbabilityTheory.gaussianPDFReal 0 v (x - y) *
      Real.exp ((if y ≤ 0 then lm - 2 * ε else lp + 2 * ε) * y)
    obtain ⟨hLp, hLlim, _⟩ :=
      tendsto_log_integral_gaussianPDFReal_sub_mul_two_sided_exp_div v hv (lm + 2 * ε) (lp - 2 * ε)
    obtain ⟨hUp, hUlim, _⟩ :=
      tendsto_log_integral_gaussianPDFReal_sub_mul_two_sided_exp_div v hv (lm - 2 * ε) (lp + 2 * ε)
    have hLo : Tendsto (fun x => Real.log C⁻¹ / x + Real.log (L x) / x - ε) atTop (𝓝 (lp - 3 * ε)) := by
      simpa only [zero_add, show lp - 2 * ε - ε = lp - 3 * ε by ring] using
        ((hconst tendsto_inv_atTop_zero C⁻¹).add hLlim).sub_const ε
    have hHi : Tendsto (fun x => Real.log C / x + Real.log (U x) / x + ε) atTop (𝓝 (lp + 3 * ε)) := by
      simpa only [zero_add, show lp + 2 * ε + ε = lp + 3 * ε by ring] using
        ((hconst tendsto_inv_atTop_zero C).add hUlim).add_const ε
    have hlo : lp - δ < lp - 3 * ε := by dsimp [ε]; linarith
    have hhi : lp + 3 * ε < lp + δ := by dsimp [ε]; linarith
    filter_upwards [eventually_gt_atTop (0 : ℝ), hLo.eventually_const_lt hlo, hHi.eventually_lt_const hhi]
      with x hx hxl hxu
    have hdiv : |x| / x = 1 := by rw [abs_of_pos hx, div_self hx.ne']
    have hCL : C⁻¹ * Real.exp (-ε * |x|) * L x ≤ g x := (hCcmp x).1
    have hCU : g x ≤ C * Real.exp (ε * |x|) * U x := (hCcmp x).2
    have hleft : Real.log (C⁻¹ * Real.exp (-ε * |x|) * L x) / x ≤ Real.log (g x) / x :=
      div_le_div_of_nonneg_right (Real.log_le_log
        (mul_pos (mul_pos (inv_pos.mpr hC) (Real.exp_pos _)) (hLp x).2) hCL) hx.le
    have hright : Real.log (g x) / x ≤ Real.log (C * Real.exp (ε * |x|) * U x) / x :=
      div_le_div_of_nonneg_right (Real.log_le_log (hg x) hCU) hx.le
    rw [log_gaussian_scale_div C⁻¹ (-ε) x (L x) (inv_pos.mpr hC) (hLp x).2, hdiv] at hleft
    rw [log_gaussian_scale_div C ε x (U x) hC (hUp x).2, hdiv] at hright
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

end GaussianAnalysis
end
