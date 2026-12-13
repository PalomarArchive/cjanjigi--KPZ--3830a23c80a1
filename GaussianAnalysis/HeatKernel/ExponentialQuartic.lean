module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Quartic control by exponential weights

A quartic spatial factor is bounded by an arbitrarily small exponential rate in
each coordinate. This supplies both the upper and reciprocal lower bounds
used at arXiv:2208.11255v3, lines 1290–1293.
-/

public section

namespace GaussianAnalysis

theorem exists_quartic_le_exp_abs_mul {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ x y : ℝ, 1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ) ≤
      D * Real.exp (ε * |x|) * Real.exp (ε * |y|) := by
  let B := 24 / ε ^ 4
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hfour (x : ℝ) : |x| ^ (4 : ℝ) ≤ B * Real.exp (ε * |x|) := by
    have hexp := Real.pow_div_factorial_le_exp (ε * |x|) (by positivity) 4
    norm_num [Nat.factorial, mul_pow] at hexp
    have hε4 : 0 < ε ^ 4 := by positivity
    rw [show |x| ^ (4 : ℝ) = |x| ^ (4 : ℕ) by norm_num]
    calc
      |x| ^ (4 : ℕ) = (ε ^ 4 * |x| ^ 4) / ε ^ 4 := by field_simp
      _ ≤ (24 * Real.exp (ε * |x|)) / ε ^ 4 := by
        exact div_le_div_of_nonneg_right (by linarith only [hexp]) hε4.le
      _ = B * Real.exp (ε * |x|) := by dsimp [B]; ring
  have he (x : ℝ) : 1 ≤ Real.exp (ε * |x|) :=
    Real.one_le_exp_iff.mpr (mul_nonneg hε.le (abs_nonneg _))
  refine ⟨1 + 2 * B, by positivity, ?_⟩
  intro x y
  have h₁ : 1 ≤ Real.exp (ε * |x|) * Real.exp (ε * |y|) := by
    calc
      1 = 1 * 1 := by ring
      _ ≤ _ := mul_le_mul (he x) (he y) zero_le_one (Real.exp_pos _).le
  have hx : |x| ^ (4 : ℝ) ≤ B * Real.exp (ε * |x|) * Real.exp (ε * |y|) :=
    (hfour x).trans (le_mul_of_one_le_right (by positivity) (he y))
  have hy : |y| ^ (4 : ℝ) ≤ B * Real.exp (ε * |x|) * Real.exp (ε * |y|) := by
    calc
      _ ≤ B * Real.exp (ε * |y|) := hfour y
      _ ≤ (B * Real.exp (ε * |y|)) * Real.exp (ε * |x|) :=
        le_mul_of_one_le_right (by positivity) (he x)
      _ = _ := by ring
  nlinarith only [h₁, hx, hy]

end GaussianAnalysis
end
