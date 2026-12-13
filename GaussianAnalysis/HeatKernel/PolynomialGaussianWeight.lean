module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

public section
namespace GaussianAnalysis

theorem one_add_rpow_four_mul_exp_le {a : ℝ} (ha : 0 < a) (y : ℝ) :
    (1 + |y| ^ (4 : ℝ)) * Real.exp (-(a * y ^ 2)) ≤
      (1 + 8 / a ^ 2) * Real.exp (-(a / 2 * y ^ 2)) := by
  have h4 : |y| ^ (4 : ℝ) = y ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact Even.pow_abs ⟨2, rfl⟩ y
  rw [h4]
  have hu : 0 ≤ a / 2 * y ^ 2 := by positivity
  have h1 := Real.pow_div_factorial_le_exp (a / 2 * y ^ 2) hu 2
  have hfac : (a / 2 * y ^ 2) ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ) = a ^ 2 * y ^ 4 / 8 := by
    norm_num [Nat.factorial]
    ring
  rw [hfac, div_le_iff₀ (by norm_num : (0 : ℝ) < 8)] at h1
  have hy4 : y ^ 4 ≤ 8 / a ^ 2 * Real.exp (a / 2 * y ^ 2) := by
    have ha2 : 0 < a ^ 2 := by positivity
    calc y ^ 4 = a ^ 2 * y ^ 4 / a ^ 2 := by field_simp
      _ ≤ Real.exp (a / 2 * y ^ 2) * 8 / a ^ 2 := by gcongr
      _ = 8 / a ^ 2 * Real.exp (a / 2 * y ^ 2) := by ring
  set E2 := Real.exp (-(a / 2 * y ^ 2)) with hE2
  have hE : Real.exp (-(a * y ^ 2)) = E2 * E2 := by
    rw [hE2, ← Real.exp_add]
    ring_nf
  have hEp : Real.exp (a / 2 * y ^ 2) * E2 = 1 := by
    rw [hE2, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hE2nn : 0 ≤ E2 := (Real.exp_pos _).le
  have hE2le : E2 ≤ 1 := by
    rw [hE2]
    exact Real.exp_le_one_iff.2 (by linarith)
  rw [hE]
  calc (1 + y ^ 4) * (E2 * E2) = E2 * E2 + y ^ 4 * E2 * E2 := by ring
    _ ≤ E2 * 1 + (8 / a ^ 2 * Real.exp (a / 2 * y ^ 2)) * E2 * E2 := by
        gcongr
    _ = (1 + 8 / a ^ 2) * E2 := by
        rw [show 8 / a ^ 2 * Real.exp (a / 2 * y ^ 2) * E2 * E2 =
          8 / a ^ 2 * (Real.exp (a / 2 * y ^ 2) * E2) * E2 by ring, hEp]
        ring


end GaussianAnalysis
end
