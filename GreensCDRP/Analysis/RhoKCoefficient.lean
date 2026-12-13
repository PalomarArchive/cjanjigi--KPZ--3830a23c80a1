module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Run 057 item KN-C: coefficients of the normalized kernel norm

The exact squared-norm coefficient `a_k = √π / (2^k Γ((k+1)/2))` of the normalized chaos kernels
is `1` at order `0`, is positive at every order, and satisfies `a_(k+2) = a_k / (2(k+1))`.

Origin: Run 053 (R1, kernel norms); intake audit K (Run 057).
-/

@[expose] public section

namespace GreensCDRP

/-- The squared-norm coefficient of the normalized chaos kernel in `eq:rnchaos`. -/
noncomputable def rhoKNormCoefficient (k : ℕ) : ℝ :=
  Real.sqrt Real.pi / ((2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2))

/-- The order-zero coefficient in `eq:rnchaos` is one. -/
theorem rhoK_norm_coefficient_zero :
    Real.sqrt Real.pi / ((2 : ℝ) ^ 0 * Real.Gamma (((0 : ℕ) + 1 : ℝ) / 2)) = 1 := by
  norm_num only [pow_zero, Nat.cast_zero, zero_add, one_mul]
  rw [Real.Gamma_one_half_eq, div_self (Real.sqrt_pos.2 Real.pi_pos).ne']

/-- The normalized squared-norm coefficient in `eq:rnchaos` is positive at every order. -/
theorem rhoK_norm_coefficient_pos (k : ℕ) :
    0 < Real.sqrt Real.pi / ((2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2)) := by
  exact div_pos (Real.sqrt_pos.2 Real.pi_pos)
    (mul_pos (pow_pos two_pos _) (Real.Gamma_pos_of_pos (by positivity)))

/-- Two iterations of the coefficient in `eq:rnchaos` have ratio `1/(2(k+1))`. -/
theorem rhoK_norm_coefficient_add_two (k : ℕ) :
    Real.sqrt Real.pi /
        ((2 : ℝ) ^ (k + 2) * Real.Gamma (((k + 2 : ℕ) + 1 : ℝ) / 2)) =
      (Real.sqrt Real.pi / ((2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2))) /
        (2 * ((k : ℝ) + 1)) := by
  have hpos : 0 < ((k : ℝ) + 1) / 2 := by positivity
  have hshift : (((k + 2 : ℕ) + 1 : ℝ) / 2) = ((k : ℝ) + 1) / 2 + 1 := by
    push_cast
    ring
  rw [hshift, Real.Gamma_add_one hpos.ne', pow_add]
  have hG : Real.Gamma (((k : ℝ) + 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos hpos).ne'
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have hpow : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

end GreensCDRP

end
