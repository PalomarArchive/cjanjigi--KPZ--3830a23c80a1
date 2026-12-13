module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-! Pointwise symmetry and Gaussian domination for centered normal densities. -/

@[expose] public section
namespace GaussianAnalysis
open ProbabilityTheory
open scoped NNReal

/-- A centered Gaussian density is symmetric in the displacement of its endpoints
(the formula `ProbabilityTheory.gaussianPDFReal`). -/
theorem gaussianPDFReal_centered_sub_comm (v : ℝ≥0) (x y : ℝ) :
    gaussianPDFReal 0 v (y - x) = gaussianPDFReal 0 v (x - y) := by
  simp only [gaussianPDFReal, sub_zero]
  rw [show y - x = -(x - y) from (neg_sub x y).symm, neg_sq]

/-- Completing the square bounds a translated centered Gaussian by a Gaussian weight
with exponent `−z²/(4u)` (the formula `ProbabilityTheory.gaussianPDFReal`). -/
theorem gaussianPDFReal_le_gaussian_weight {u : ℝ≥0} (hu : 0 < u) (x z : ℝ) :
    gaussianPDFReal 0 u (x - z) ≤
      (Real.sqrt (2 * Real.pi * u))⁻¹ * Real.exp (x ^ 2 / (2 * u)) *
        Real.exp (-(1 / (4 * u) * z ^ 2)) := by
  -- Compare the exponents after completing the square.
  have huR : 0 < (u : ℝ) := hu
  simp only [gaussianPDFReal, sub_zero]
  rw [mul_assoc (Real.sqrt (2 * Real.pi * u))⁻¹, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
    (inv_nonneg.2 (Real.sqrt_nonneg _))
  have hsquare : (x ^ 2 / (2 * u) + -(1 / (4 * u) * z ^ 2)) -
      (-(x - z) ^ 2 / (2 * u)) = (2 * x - z) ^ 2 / (4 * u) := by
    field_simp
    ring
  have hnonneg : 0 ≤ (2 * x - z) ^ 2 / (4 * u) :=
    div_nonneg (sq_nonneg _) (mul_pos (by norm_num) huR).le
  linarith only [hsquare, hnonneg]

end GaussianAnalysis
end
