module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import GaussianAnalysis.HeatKernel.PolynomialGaussianWeight
import Mathlib.Tactic

/-!
# Gaussian weights for measure-continuity tests

The weight (1 + |x|^4 + |y|^4) in `prop:conv`(i) is absorbed by the slack of the two
Gaussians, as in L24 for the proof of `thm:jcont`(i), arXiv:2208.11255v3, lines 1546–1550.
-/

public section

namespace GaussianAnalysis

theorem exists_gaussian_test_weight_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x y : ℝ,
      (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) *
          Real.exp (-(b * (x - y) ^ 2)) * Real.exp (-(a * y ^ 2)) ≤
        C * Real.exp (-(c * x ^ 2)) * Real.exp (-(b / 2 * (x - y) ^ 2)) := by
  let d := min (a / 3) (b / 4)
  have hd : 0 < d := by dsimp [d]; positivity
  have hda : 3 * d ≤ a := by dsimp [d]; linarith [min_le_left (a / 3) (b / 4)]
  have hdb : 2 * d ≤ b / 2 := by dsimp [d]; linarith [min_le_right (a / 3) (b / 4)]
  let C := 1 + 8 / d ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C * C, d / 2, mul_pos hC hC, by positivity, fun x y => ?_⟩
  have hsplit : d * x ^ 2 + d * y ^ 2 ≤ b / 2 * (x - y) ^ 2 + a * y ^ 2 := by
    have hxy : x ^ 2 ≤ 2 * ((x - y) ^ 2 + y ^ 2) := by
      nlinarith [sq_nonneg (x - 2 * y)]
    nlinarith only [mul_le_mul_of_nonneg_left hxy hd.le,
      mul_le_mul_of_nonneg_right hda (sq_nonneg y),
      mul_le_mul_of_nonneg_right hdb (sq_nonneg (x - y))]
  have hshape : Real.exp (-(b * (x - y) ^ 2)) * Real.exp (-(a * y ^ 2)) ≤
      Real.exp (-(d * x ^ 2)) * Real.exp (-(d * y ^ 2)) *
        Real.exp (-(b / 2 * (x - y) ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hsplit]
  have hpoly : 1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ) ≤
      (1 + |x| ^ (4 : ℝ)) * (1 + |y| ^ (4 : ℝ)) := by
    nlinarith only [mul_nonneg (Real.rpow_nonneg (abs_nonneg x) (4 : ℝ))
      (Real.rpow_nonneg (abs_nonneg y) (4 : ℝ))]
  calc
    _ = (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) *
        (Real.exp (-(b * (x - y) ^ 2)) * Real.exp (-(a * y ^ 2))) := by ring
    _ ≤ ((1 + |x| ^ (4 : ℝ)) * (1 + |y| ^ (4 : ℝ))) *
        (Real.exp (-(d * x ^ 2)) * Real.exp (-(d * y ^ 2)) *
          Real.exp (-(b / 2 * (x - y) ^ 2))) := by gcongr
    _ = (((1 + |x| ^ (4 : ℝ)) * Real.exp (-(d * x ^ 2))) *
        ((1 + |y| ^ (4 : ℝ)) * Real.exp (-(d * y ^ 2)))) *
          Real.exp (-(b / 2 * (x - y) ^ 2)) := by ring
    _ ≤ ((C * Real.exp (-(d / 2 * x ^ 2))) * C) * Real.exp (-(b / 2 * (x - y) ^ 2)) := by
      have hy : (1 + |y| ^ (4 : ℝ)) * Real.exp (-(d * y ^ 2)) ≤ C :=
        (one_add_rpow_four_mul_exp_le hd y).trans
          (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.2 (neg_nonpos.mpr (by positivity))))
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (one_add_rpow_four_mul_exp_le hd x) hy (by positivity) (by positivity))
        (Real.exp_pos _).le
    _ = _ := by ring

end GaussianAnalysis
end
