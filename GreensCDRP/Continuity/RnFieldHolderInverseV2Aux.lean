module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! # Exponential absorption for the reciprocal Hölder estimate

Real bookkeeping for `prop:rncont`(iii), with amended E13/D2.
-/

@[expose] public section

namespace GreensCDRP

/-- The internal negative-moment exponential is absorbed by the exponential in
`prop:rncont`(iii), as specified in amended E13/D2. -/
theorem inverse_holder_exponential_absorption {p θ C₀ Cₙ r T K B : ℝ}
    (hp : 4 ≤ p) (hθ : θ ∈ Set.Ioo 0 1) (hC₀ : 0 < C₀)
    (hCₙ : 0 < Cₙ) (hr : 0 ≤ r) (hT : 1 ≤ T) (hK : 1 ≤ K) (hB : 1 ≤ B) :
    let C := C₀ * Cₙ ^ r + C₀ + r * Cₙ + 1
    (C₀ * Real.exp (C₀ * B ^ (p / θ) * T ^ (p / (4 * θ))) * K ^ p) *
        (Cₙ * Real.exp (Cₙ * T * B ^ 4)) ^ r ≤
      C * Real.exp (C * B ^ (p / θ) * T ^ (p / (4 * θ))) * K ^ p := by
  intro C
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  let U := B ^ (p / θ) * T ^ (p / (4 * θ))
  have hU0 : 0 ≤ U := mul_nonneg (Real.rpow_nonneg hB0 _) (Real.rpow_nonneg hT0 _)
  -- The printed power dominates the scaled time horizon `TB⁴`.
  have hpθ : 4 ≤ p / θ := by
    rw [le_div_iff₀ hθ.1]
    linarith only [hp, hθ.2]
  have hp4θ : 1 ≤ p / (4 * θ) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) hθ.1)]
    linarith only [hp, hθ.2]
  have hB4 : B ^ 4 ≤ B ^ (p / θ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hB hpθ
  have hT1 : T ≤ T ^ (p / (4 * θ)) := by
    conv_lhs => rw [← Real.rpow_one T]
    exact Real.rpow_le_rpow_of_exponent_le hT hp4θ
  have hTB : T * B ^ 4 ≤ U := by
    rw [mul_comm T]
    exact mul_le_mul hB4 hT1 hT0 (Real.rpow_nonneg hB0 _)
  have hcoef : C₀ * Cₙ ^ r ≤ C := by
    dsimp only [C]
    linarith only [mul_nonneg hr hCₙ.le, hC₀]
  have hrate : C₀ + r * Cₙ ≤ C := by
    dsimp only [C]
    linarith only [mul_nonneg hC₀.le (Real.rpow_nonneg hCₙ.le r)]
  -- Taking the fixed positive power preserves the exponential form.
  have hpow : (Cₙ * Real.exp (Cₙ * T * B ^ 4)) ^ r =
      Cₙ ^ r * Real.exp (r * Cₙ * (T * B ^ 4)) := by
    rw [Real.mul_rpow hCₙ.le (Real.exp_nonneg _), ← Real.exp_mul]
    congr 2
    ring
  have hexp : Real.exp (C₀ * U) * Real.exp (r * Cₙ * (T * B ^ 4)) ≤
      Real.exp (C * U) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    calc
      C₀ * U + r * Cₙ * (T * B ^ 4) ≤ C₀ * U + r * Cₙ * U :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hTB (mul_nonneg hr hCₙ.le))
      _ = (C₀ + r * Cₙ) * U := by ring
      _ ≤ C * U := mul_le_mul_of_nonneg_right hrate hU0
  rw [hpow]
  calc
    (C₀ * Real.exp (C₀ * B ^ (p / θ) * T ^ (p / (4 * θ))) * K ^ p) *
        (Cₙ ^ r * Real.exp (r * Cₙ * (T * B ^ 4))) =
      (C₀ * Cₙ ^ r) *
        (Real.exp (C₀ * U) * Real.exp (r * Cₙ * (T * B ^ 4))) * K ^ p := by
          simp only [U, mul_assoc]
          ring
    _ ≤ C * Real.exp (C * U) * K ^ p :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hcoef hexp (by positivity) (by dsimp only [C]; positivity))
        (Real.rpow_nonneg hK0 _)
    _ = _ := by simp only [U, mul_assoc]

end GreensCDRP

end
