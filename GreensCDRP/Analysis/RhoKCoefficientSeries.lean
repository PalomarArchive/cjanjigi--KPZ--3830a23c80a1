module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
import GreensCDRP.Analysis.RhoKCoefficient

/-!
# Run 057 item KN-S: the coefficient series is entire

For every `m` and every real `l`, the series `∑ (k+1)^m √a_k l^k` converges, where
`a_k = √π / (2^k Γ((k+1)/2))` is the exact squared-norm coefficient of the normalized kernels.

Origin: Run 053 (R1, kernel norms); intake audit K (Run 057), which also supplied the calibration.
-/

public section

namespace GreensCDRP

/-- A nonnegative sequence with `f (k + 2) ≤ f k / 2` from some index on is summable. -/
private lemma summable_of_two_step_le_half {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (N : ℕ)
    (h : ∀ k, N ≤ k → f (k + 2) ≤ 1 / 2 * f k) : Summable f := by
  apply Summable.even_add_odd
  · refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    rw [Real.norm_of_nonneg (hf _), Real.norm_of_nonneg (hf _),
      show 2 * (n + 1) = 2 * n + 2 by ring]
    exact h _ (by omega)
  · refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    rw [Real.norm_of_nonneg (hf _), Real.norm_of_nonneg (hf _),
      show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring]
    exact h _ (by omega)

/-- The unweighted series at a nonnegative argument. -/
private lemma summable_sqrt_coeff_mul_pow (L : ℝ) (hL : 0 ≤ L) :
    Summable (fun k : ℕ => Real.sqrt (Real.sqrt Real.pi /
        ((2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2))) * L ^ k) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * L ^ 4)
  refine summable_of_two_step_le_half
    (fun k => mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hL _)) N ?_
  intro k hk
  have hrec := rhoK_norm_coefficient_add_two k
  have hkN : (2 * L ^ 4 : ℝ) ≤ k := le_trans hN (by exact_mod_cast hk)
  have hpos : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
  have hs : 0 < Real.sqrt (2 * ((k : ℝ) + 1)) := Real.sqrt_pos.2 hpos
  have hsq : 2 * L ^ 2 ≤ Real.sqrt (2 * ((k : ℝ) + 1)) := by
    rw [show 2 * L ^ 2 = Real.sqrt ((2 * L ^ 2) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hA : 0 ≤ Real.sqrt (Real.sqrt Real.pi /
      ((2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2))) * L ^ k :=
    mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hL _)
  rw [hrec, Real.sqrt_div' _ hpos.le, div_mul_eq_mul_div, div_le_iff₀ hs, pow_add]
  calc Real.sqrt (Real.sqrt Real.pi / ((2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2))) *
        (L ^ k * L ^ 2)
      = (Real.sqrt (Real.sqrt Real.pi / ((2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2))) *
          L ^ k) * L ^ 2 := by ring
    _ ≤ (Real.sqrt (Real.sqrt Real.pi / ((2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2))) *
          L ^ k) * (Real.sqrt (2 * ((k : ℝ) + 1)) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hA
    _ = 1 / 2 * (Real.sqrt (Real.sqrt Real.pi /
          ((2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2))) * L ^ k) *
          Real.sqrt (2 * ((k : ℝ) + 1)) := by ring

/-- Polynomially weighted square roots of the exact coefficients have an entire series. -/
theorem summable_sqrt_rhoK_norm_coefficient (m : ℕ) (l : ℝ) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) ^ m *
      Real.sqrt (Real.sqrt Real.pi /
        ((2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2))) * l ^ k) := by
  refine Summable.of_norm_bounded
    (summable_sqrt_coeff_mul_pow ((2 : ℝ) ^ m * |l|) (by positivity)) ?_
  intro k
  have hk : ((k : ℝ) + 1) ≤ 2 ^ k := by
    have h := Nat.lt_two_pow_self (n := k)
    exact_mod_cast h
  have hc : 0 ≤ Real.sqrt (Real.sqrt Real.pi /
      ((2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2))) * |l| ^ k :=
    mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (abs_nonneg l) _)
  calc ‖((k : ℝ) + 1) ^ m * Real.sqrt (Real.sqrt Real.pi /
        ((2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2))) * l ^ k‖
      = ((k : ℝ) + 1) ^ m * (Real.sqrt (Real.sqrt Real.pi /
          ((2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2))) * |l| ^ k) := by
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_pow, Real.norm_eq_abs]
        ring
    _ ≤ ((2 : ℝ) ^ k) ^ m * (Real.sqrt (Real.sqrt Real.pi /
          ((2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2))) * |l| ^ k) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hk m) hc
    _ = Real.sqrt (Real.sqrt Real.pi /
          ((2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2))) * ((2 : ℝ) ^ m * |l|) ^ k := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m k]
        ring

end GreensCDRP

end
