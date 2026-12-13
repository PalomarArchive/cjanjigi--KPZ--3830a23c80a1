module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic

/-! # Coefficient estimates for the CDRP charts

Shared constant absorption and envelope conversion in `prop:rncont`.
-/

@[expose] public section
namespace GreensCDRP
open scoped ENNReal

/-- The chart coefficient after Jensen is absorbed into the exponential and spatial
factors in `prop:rncont`, with the explicit constant unchanged. -/
lemma holder_moment_coefficient_le {p q Ci Ck T K B : ℝ} (hp : 4 ≤ p) (hq : 0 < q) (hCi : 0 ≤ Ci)
    (hCk : 0 ≤ Ck) (hT : 1 ≤ T) (hK : 1 ≤ K) (hB : 1 ≤ B) :
    (Ci * Real.exp (Ci * B ^ 4 * T) * ((2 * T) ^ q * (2 * K) ^ q * (2 * B) ^ q) * Ck) ^ (p / q) ≤
      ((Ci * Ck) ^ (p / q) * 8 ^ p * 24 + p / q * Ci + 1) *
        Real.exp (((Ci * Ck) ^ (p / q) * 8 ^ p * 24 + p / q * Ci + 1) * B ^ p * T ^ (p / 4)) *
          K ^ p := by
  have hp0 : 0 < p := by linarith
  have hpq : 0 ≤ p / q := div_nonneg hp0.le hq.le
  set u : ℝ := B ^ p * T ^ (p / 4) with hu
  have hT0 : 0 ≤ T := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hu0 : 0 ≤ u := by positivity
  -- `B⁴T ≤ u`
  have hB4 : B ^ 4 ≤ B ^ p := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hB (by exact_mod_cast hp)
  have hT1 : T ≤ T ^ (p / 4) := by
    conv_lhs => rw [← Real.rpow_one T]
    exact Real.rpow_le_rpow_of_exponent_le hT (by linarith)
  have hBT : B ^ 4 * T ≤ u := mul_le_mul hB4 hT1 hT0 (by positivity)
  -- `(TB)^p ≤ u⁴ ≤ 24 e^u`
  have hTB : T ^ p * B ^ p ≤ u ^ 4 := by
    have e1 : (T ^ (p / 4)) ^ 4 = T ^ p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0]; norm_num
    have e2 : B ^ p ≤ (B ^ p) ^ 4 := by
      have h1 : 1 ≤ B ^ p := Real.one_le_rpow hB hp0.le
      calc B ^ p = (B ^ p) ^ 1 := (pow_one _).symm
        _ ≤ (B ^ p) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    rw [hu, mul_pow, e1, mul_comm (T ^ p)]
    exact mul_le_mul_of_nonneg_right e2 (by positivity)
  have hexp4 : u ^ 4 ≤ 24 * Real.exp u := by
    have h := Real.pow_div_factorial_le_exp u hu0 4
    norm_num [Nat.factorial] at h
    linarith
  -- the left side in closed form
  have hL : (Ci * Real.exp (Ci * B ^ 4 * T) * ((2 * T) ^ q * (2 * K) ^ q * (2 * B) ^ q) * Ck)
      ^ (p / q) = (Ci * Ck) ^ (p / q) * Real.exp (p / q * Ci * (B ^ 4 * T)) *
        (8 ^ p * (T ^ p * B ^ p) * K ^ p) := by
    have hq' : q * (p / q) = p := by field_simp
    have hpow : ∀ x : ℝ, 0 ≤ x → (x ^ q) ^ (p / q) = x ^ p := fun x hx => by
      rw [← Real.rpow_mul hx, hq']
    have hE0 : 0 ≤ Real.exp (Ci * B ^ 4 * T) := Real.exp_nonneg _
    rw [show Ci * Real.exp (Ci * B ^ 4 * T) * ((2 * T) ^ q * (2 * K) ^ q * (2 * B) ^ q) * Ck
        = (Ci * Ck) * Real.exp (Ci * B ^ 4 * T) * (((2 * T) ^ q * (2 * K) ^ q) * (2 * B) ^ q)
        by ring]
    rw [Real.mul_rpow (x := (Ci * Ck) * Real.exp (Ci * B ^ 4 * T))
        (y := ((2 * T) ^ q * (2 * K) ^ q) * (2 * B) ^ q) (by positivity) (by positivity),
      Real.mul_rpow (x := Ci * Ck) (y := Real.exp (Ci * B ^ 4 * T)) (by positivity) hE0,
      Real.mul_rpow (x := (2 * T) ^ q * (2 * K) ^ q) (y := (2 * B) ^ q) (by positivity)
        (by positivity),
      Real.mul_rpow (x := (2 * T) ^ q) (y := (2 * K) ^ q) (by positivity) (by positivity),
      hpow (2 * T) (by positivity), hpow (2 * K) (by positivity), hpow (2 * B) (by positivity),
      ← Real.exp_mul, Real.mul_rpow (x := (2 : ℝ)) (y := T) (by norm_num) hT0,
      Real.mul_rpow (x := (2 : ℝ)) (y := K) (by norm_num) hK0,
      Real.mul_rpow (x := (2 : ℝ)) (y := B) (by norm_num) hB0]
    have h8 : (8 : ℝ) ^ p = 2 ^ p * 2 ^ p * 2 ^ p := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num), ← Real.mul_rpow (by norm_num)
        (by norm_num)]; norm_num
    rw [h8, show Ci * B ^ 4 * T * (p / q) = p / q * Ci * (B ^ 4 * T) by ring]
    ring
  rw [hL]
  set X : ℝ := (Ci * Ck) ^ (p / q) * 8 ^ p * 24
  have hX0 : 0 ≤ X := by positivity
  have hE : Real.exp (p / q * Ci * (B ^ 4 * T)) ≤ Real.exp (p / q * Ci * u) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hBT (by positivity))
  have hE2 : Real.exp (p / q * Ci * u) * Real.exp u ≤
      Real.exp ((X + p / q * Ci + 1) * u) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hTB' : T ^ p * B ^ p ≤ 24 * Real.exp u := hTB.trans hexp4
  have hX1 : X ≤ X + p / q * Ci + 1 := by linarith [mul_nonneg hpq hCi]
  calc (Ci * Ck) ^ (p / q) * Real.exp (p / q * Ci * (B ^ 4 * T)) *
        (8 ^ p * (T ^ p * B ^ p) * K ^ p)
      ≤ (Ci * Ck) ^ (p / q) * Real.exp (p / q * Ci * u) *
        (8 ^ p * (24 * Real.exp u) * K ^ p) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hE (by positivity))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTB' (by positivity))
            (by positivity)) (by positivity) (by positivity)
    _ = X * (Real.exp (p / q * Ci * u) * Real.exp u) * K ^ p := by ring
    _ ≤ (X + p / q * Ci + 1) * Real.exp ((X + p / q * Ci + 1) * u) * K ^ p :=
        mul_le_mul_of_nonneg_right (mul_le_mul hX1 hE2 (by positivity) (by positivity))
          (by positivity)
    _ = _ := by rw [hu]; ring_nf

/-- A finite envelope, or a zero coefficient, permits the real-valued KC bound
used at fixed temperature in `prop:rncont`. -/
lemma ofReal_mul_le_toReal {X : ℝ} {D : ℝ≥0∞} (hX : 0 ≤ X) (h : D ≠ ⊤ ∨ X = 0) :
    ENNReal.ofReal X * D ≤ ENNReal.ofReal (X * D.toReal) := by
  rcases h with hD | hX0
  · rw [ENNReal.ofReal_mul hX, ENNReal.ofReal_toReal hD]
  · rw [hX0, ENNReal.ofReal_zero, zero_mul]
    exact zero_le

/-- After Jensen, the real envelope factor is bounded by its extended power
(`prop:rncont`). -/
lemma ofReal_rpow_toReal_le {X r : ℝ} {D : ℝ≥0∞} (hX : 0 ≤ X) (hr : 0 ≤ r) :
    ENNReal.ofReal ((X * D.toReal) ^ r) ≤ ENNReal.ofReal (X ^ r) * D ^ r := by
  rw [Real.mul_rpow hX ENNReal.toReal_nonneg, ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr]
  gcongr
  exact ENNReal.ofReal_toReal_le

/-- Concavity bounds the sum of coordinate increments in the reciprocal argument
of `prop:rncont`. -/
lemma sum_four_rpow_le {θ a₀ a₁ a₂ a₃ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (n₀ : 0 ≤ a₀) (n₁ : 0 ≤ a₁) (n₂ : 0 ≤ a₂) (n₃ : 0 ≤ a₃) :
    (a₀ + a₁ + a₂ + a₃) ^ θ ≤ a₀ ^ θ + a₁ ^ θ + a₂ ^ θ + a₃ ^ θ := by
  have s : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) ^ θ ≤ x ^ θ + y ^ θ :=
    fun x y hx hy => Real.rpow_add_le_add_rpow hx hy h0 h1
  have e1 := s _ _ (by positivity : 0 ≤ a₀ + a₁ + a₂) n₃
  have e2 := s _ _ (by positivity : 0 ≤ a₀ + a₁) n₂
  have e3 := s _ _ n₀ n₁
  linarith

/-- Concavity bounds the sum of coordinate increments in the reciprocal argument
of `prop:rncont`. -/
lemma sum_five_rpow_le {θ a₀ a₁ a₂ a₃ a₄ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (n₀ : 0 ≤ a₀) (n₁ : 0 ≤ a₁) (n₂ : 0 ≤ a₂) (n₃ : 0 ≤ a₃) (n₄ : 0 ≤ a₄) :
    (a₀ + a₁ + a₂ + a₃ + a₄) ^ θ ≤ a₀ ^ θ + a₁ ^ θ + a₂ ^ θ + a₃ ^ θ + a₄ ^ θ := by
  have hsplit := Real.rpow_add_le_add_rpow
    (by positivity : 0 ≤ a₀ + a₁ + a₂ + a₃) n₄ h0 h1
  exact hsplit.trans (add_le_add (sum_four_rpow_le h0 h1 n₀ n₁ n₂ n₃) le_rfl)

end GreensCDRP
end
