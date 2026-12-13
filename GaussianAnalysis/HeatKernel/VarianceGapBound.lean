module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

public section
namespace GaussianAnalysis
open ProbabilityTheory

/-- A real Gaussian density with variance at least `d` is dominated by the
corresponding variance-`d` prefactor and any centered Gaussian exponent allowed
by its variance. The center is arbitrary. -/
theorem gaussianPDFReal_le_of_variance_gap {d v a : ℝ} (hd : 0 < d) (hdv : d ≤ v)
    (ha : a ≤ 1 / (2 * v)) (μ x : ℝ) :
    gaussianPDFReal μ (NNReal.mk v (hd.le.trans hdv)) x ≤
      (Real.sqrt (2 * Real.pi * d))⁻¹ * Real.exp (-(a * (x - μ) ^ 2)) := by
  have hv : 0 < v := hd.trans_le hdv
  have hpre : (Real.sqrt (2 * Real.pi * v))⁻¹ ≤ (Real.sqrt (2 * Real.pi * d))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos_of_pos (by positivity)) (Real.sqrt_le_sqrt (by gcongr))
  have he : -((x - μ) ^ 2) / (2 * v) ≤ -(a * (x - μ) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right ha (sq_nonneg (x - μ))
    rw [one_div, inv_mul_eq_div] at hmul
    rw [neg_div]
    exact neg_le_neg hmul
  rw [gaussianPDFReal_def]
  change (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-((x - μ) ^ 2) / (2 * v)) ≤ _
  exact mul_le_mul hpre (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by positivity)

end GaussianAnalysis
end
