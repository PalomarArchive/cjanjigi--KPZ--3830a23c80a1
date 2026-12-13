module

public import PathLaws.Frozen.BI.P2TwoSided.TwoSidedBrownianCovariance
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Spatial covariance integrals for stationary calibration

Source: `SHE`, `lm:stat`, lane B repair 2. The density below gives the
spatial weights in the masses A and C. All covariance expressions use the
sealed two-sided Brownian covariance.
-/

open MeasureTheory Set
open scoped Interval

namespace KPZErgodicity.StationaryMean

/-- The ordinary exponential density used in `SHE`, `lm:stat`, lane B repair 2.
The probability and moment statements require a positive rate. -/
noncomputable def calibrationDensity (q x : ℝ) : ℝ :=
  q * Real.exp (-q * |x|) / 2

private theorem exp_abs_moment (q : ℝ) (hq : 0 < q) (n : ℕ) :
    Integrable (fun x : ℝ => Real.exp (-q * |x|) * |x| ^ n) ∧
      (∫ x : ℝ, Real.exp (-q * |x|) * |x| ^ n) =
        2 * (n.factorial : ℝ) / q ^ (n + 1) := by
  -- Reflection reduces the whole-line moment to the Euler Gamma integral.
  have hgamma := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (n : ℝ) + 1) (by positivity) hq
  simp only [add_sub_cancel_right, Real.rpow_natCast,
    Real.Gamma_nat_eq_factorial, one_div] at hgamma
  rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; rfl,
    Real.rpow_natCast, inv_pow] at hgamma
  have heq : (∫ x : ℝ, Real.exp (-q * |x|) * |x| ^ n) =
      2 * (n.factorial : ℝ) / q ^ (n + 1) := by
    change (∫ x : ℝ, (fun t : ℝ => Real.exp (-q * t) * t ^ n) |x|) = _
    rw [integral_comp_abs (f := fun t => Real.exp (-q * t) * t ^ n)]
    have hhalf : (∫ x : ℝ in Ioi 0, Real.exp (-q * x) * x ^ n) =
        (q ^ (n + 1))⁻¹ * (n.factorial : ℝ) := by
      simpa only [neg_mul, mul_neg, mul_comm] using hgamma
    rw [hhalf]
    ring
  refine ⟨Integrable.of_integral_ne_zero ?_, heq⟩
  rw [heq]
  exact ne_of_gt (by positivity)

private theorem density_moment (q : ℝ) (hq : 0 < q) (n : ℕ) :
    Integrable (fun x => calibrationDensity q x * |x| ^ n) ∧
      (∫ x, calibrationDensity q x * |x| ^ n) = (n.factorial : ℝ) / q ^ n := by
  obtain ⟨hi, he⟩ := exp_abs_moment q hq n
  have hfun : (fun x => calibrationDensity q x * |x| ^ n) =
      (fun x => (q / 2) * (Real.exp (-q * |x|) * |x| ^ n)) := by
    funext x
    unfold calibrationDensity
    ring
  rw [hfun]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, he, pow_succ]
  field_simp

/-- The exponential spatial weight has total mass one; `SHE`, `lm:stat`,
lane B repair 2. -/
theorem calibrationDensity_mass (q : ℝ) (hq : 0 < q) :
    Integrable (calibrationDensity q) ∧ (∫ x, calibrationDensity q x) = 1 := by
  simpa only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    using density_moment q hq 0

/-- The first absolute spatial moment; `SHE`, `lm:stat`, lane B repair 2. -/
theorem calibrationDensity_abs_moment (q : ℝ) (hq : 0 < q) :
    Integrable (fun x => calibrationDensity q x * |x|) ∧
      (∫ x, calibrationDensity q x * |x|) = q⁻¹ := by
  simpa only [pow_one, Nat.factorial_one, Nat.cast_one, one_div]
    using density_moment q hq 1

/-- The second absolute spatial moment; `SHE`, `lm:stat`, lane B repair 2. -/
theorem calibrationDensity_sq_moment (q : ℝ) (hq : 0 < q) :
    Integrable (fun x => calibrationDensity q x * |x| ^ 2) ∧
      (∫ x, calibrationDensity q x * |x| ^ 2) = 2 / q ^ 2 := by
  simpa only [Nat.factorial_two, Nat.cast_ofNat] using density_moment q hq 2

private theorem covariance_bounds (x y : ℝ) :
    0 ≤ PathLaws.twoSidedBrownianCovariance x y ∧
      PathLaws.twoSidedBrownianCovariance x y ≤ |x| := by
  have h₁ := abs_sub x y
  have h₂ := abs_sub_abs_le_abs_sub y x
  rw [abs_sub_comm y x] at h₂
  unfold PathLaws.twoSidedBrownianCovariance
  constructor <;> linarith only [h₁, h₂]

private theorem covariance_nonneg_times (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    PathLaws.twoSidedBrownianCovariance x y = min x y := by
  unfold PathLaws.twoSidedBrownianCovariance
  rw [abs_of_nonneg hx, abs_of_nonneg hy]
  rcases le_total x y with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

private theorem covariance_opposite (x y : ℝ) (hx : x ≤ 0) (hy : 0 ≤ y) :
    PathLaws.twoSidedBrownianCovariance x y = 0 := by
  unfold PathLaws.twoSidedBrownianCovariance
  rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonpos (by linarith : x - y ≤ 0)]
  ring

private theorem covariance_reflect (x y : ℝ) :
    PathLaws.twoSidedBrownianCovariance (-x) (-y) =
      PathLaws.twoSidedBrownianCovariance x y := by
  simp only [PathLaws.twoSidedBrownianCovariance, abs_neg, neg_sub_neg, abs_sub_comm]

private theorem covariance_power_integrable (q : ℝ) (hq : 0 < q) (y : ℝ) (n : ℕ) :
    Integrable (fun x => calibrationDensity q x *
      PathLaws.twoSidedBrownianCovariance x y ^ n) := by
  -- The covariance lies between zero and the absolute time of the integrated variable.
  apply (density_moment q hq n).1.mono' (by
    unfold calibrationDensity PathLaws.twoSidedBrownianCovariance
    fun_prop)
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (by
    exact mul_nonneg (by unfold calibrationDensity; positivity)
      (pow_nonneg (covariance_bounds x y).1 n))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (covariance_bounds x y).1
    (covariance_bounds x y).2 n) (by unfold calibrationDensity; positivity)

private theorem covariance_power_split (q : ℝ) (hq : 0 < q) (y : ℝ) (hy : 0 ≤ y)
    (n : ℕ) (hn : 0 < n) :
    Integrable (fun x => calibrationDensity q x *
      PathLaws.twoSidedBrownianCovariance x y ^ n) ∧
    IntervalIntegrable (fun x => x ^ n * Real.exp (-q * x)) volume 0 y ∧
    (∫ x, calibrationDensity q x * PathLaws.twoSidedBrownianCovariance x y ^ n) =
      (q / 2) * (∫ x in 0..y, x ^ n * Real.exp (-q * x)) +
        y ^ n * Real.exp (-q * y) / 2 := by
  let f := fun x => calibrationDensity q x * PathLaws.twoSidedBrownianCovariance x y ^ n
  have hi : Integrable f := covariance_power_integrable q hq y n
  refine ⟨hi, (by fun_prop : Continuous (fun x : ℝ =>
    x ^ n * Real.exp (-q * x))).intervalIntegrable _ _, ?_⟩
  -- The opposite half-line contributes zero; the common half-line splits at y.
  have hleft : (∫ x in Iic 0, f x) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    dsimp only [f]
    rw [covariance_opposite x y hx hy, zero_pow (Nat.ne_of_gt hn), mul_zero]
  have hsmall : (∫ x in 0..y, f x) =
      (q / 2) * (∫ x in 0..y, x ^ n * Real.exp (-q * x)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hy] at hx
    dsimp only [f]
    rw [covariance_nonneg_times x y hx.1 hy, min_eq_left hx.2]
    unfold calibrationDensity
    rw [abs_of_nonneg hx.1]
    ring
  have htail : (∫ x in Ioi y, f x) = y ^ n * Real.exp (-q * y) / 2 := by
    calc
      _ = (q * y ^ n / 2) * ∫ x in Ioi y, Real.exp (-q * x) := by
        rw [← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        dsimp only [f]
        rw [covariance_nonneg_times x y (hy.trans hx.le) hy, min_eq_right hx.le]
        unfold calibrationDensity
        rw [abs_of_nonneg (hy.trans hx.le)]
        ring
      _ = _ := by
        rw [integral_exp_mul_Ioi (neg_neg_of_pos hq)]
        field_simp
  have hpos := intervalIntegral.integral_interval_add_Ioi (a := 0) hi.integrableOn
    (hi.integrableOn : IntegrableOn f (Ioi y))
  have hall := intervalIntegral.integral_Iic_add_Ioi (hi.integrableOn : IntegrableOn f (Iic 0))
    (hi.integrableOn : IntegrableOn f (Ioi 0))
  rw [hleft, zero_add] at hall
  rw [← hall, ← hpos, hsmall, htail]

private theorem exp_first_interval (q : ℝ) (hq : 0 < q) (y : ℝ) :
    IntervalIntegrable (fun x => x * Real.exp (-q * x)) volume 0 y ∧
    (∫ x in 0..y, x * Real.exp (-q * x)) =
      (1 - (1 + q * y) * Real.exp (-q * y)) / q ^ 2 := by
  have hi : IntervalIntegrable (fun x => x * Real.exp (-q * x)) volume 0 y :=
    (by fun_prop : Continuous (fun x : ℝ => x * Real.exp (-q * x))).intervalIntegrable _ _
  refine ⟨hi, ?_⟩
  -- A polynomial times the exponential is an elementary antiderivative.
  have hd (x : ℝ) : HasDerivAt
      (fun t => -(1 + q * t) * Real.exp (-q * t) / q ^ 2)
      (x * Real.exp (-q * x)) x := by
    convert (((((hasDerivAt_id x).const_mul q).const_add 1).neg).mul
      (((hasDerivAt_id x).const_mul (-q)).exp)).div_const (q ^ 2) using 1 <;>
      dsimp
    field_simp
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi
  rw [h]
  simp only [mul_zero, Real.exp_zero, mul_one, add_zero]
  ring

private theorem exp_second_interval (q : ℝ) (hq : 0 < q) (y : ℝ) :
    IntervalIntegrable (fun x => x ^ 2 * Real.exp (-q * x)) volume 0 y ∧
    (∫ x in 0..y, x ^ 2 * Real.exp (-q * x)) =
      (2 - (2 + 2 * q * y + q ^ 2 * y ^ 2) * Real.exp (-q * y)) / q ^ 3 := by
  have hi : IntervalIntegrable (fun x => x ^ 2 * Real.exp (-q * x)) volume 0 y :=
    (by fun_prop : Continuous (fun x : ℝ => x ^ 2 * Real.exp (-q * x))).intervalIntegrable _ _
  refine ⟨hi, ?_⟩
  have hd (x : ℝ) : HasDerivAt
      (fun t => -(2 + 2 * q * t + q ^ 2 * t ^ 2) * Real.exp (-q * t) / q ^ 3)
      (x ^ 2 * Real.exp (-q * x)) x := by
    convert (((((hasDerivAt_id x).const_mul (2 * q)).const_add 2).add
      (((hasDerivAt_id x).pow 2).const_mul (q ^ 2))).neg.mul
      (((hasDerivAt_id x).const_mul (-q)).exp)).div_const (q ^ 3) using 1 <;>
      dsimp
    field_simp
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi
  rw [h]
  simp only [mul_zero, Real.exp_zero, mul_one, add_zero, zero_pow (by decide : 2 ≠ 0)]
  ring

private theorem covariance_power_integral_reflect (q : ℝ) (hq : 0 < q) (y : ℝ) (n : ℕ) :
    Integrable (fun x => calibrationDensity q x *
      PathLaws.twoSidedBrownianCovariance x (-y) ^ n) ∧
    Integrable (fun x => calibrationDensity q x *
      PathLaws.twoSidedBrownianCovariance x y ^ n) ∧
    (∫ x, calibrationDensity q x * PathLaws.twoSidedBrownianCovariance x (-y) ^ n) =
      ∫ x, calibrationDensity q x * PathLaws.twoSidedBrownianCovariance x y ^ n := by
  refine ⟨covariance_power_integrable q hq (-y) n,
    covariance_power_integrable q hq y n, ?_⟩
  rw [← integral_neg_eq_self
    (fun x => calibrationDensity q x * PathLaws.twoSidedBrownianCovariance x (-y) ^ n)
    volume]
  simp only [covariance_reflect, calibrationDensity, abs_neg]

/-- The first spatial covariance integral, including at the origin;
`SHE`, `lm:stat`, lane B repair 2. -/
theorem calibrationDensity_covariance (q : ℝ) (hq : 0 < q) (y : ℝ) :
    Integrable (fun x => calibrationDensity q x * PathLaws.twoSidedBrownianCovariance x y) ∧
      (∫ x, calibrationDensity q x * PathLaws.twoSidedBrownianCovariance x y) =
        (1 - Real.exp (-q * |y|)) / (2 * q) := by
  have hpos (z : ℝ) (hz : 0 ≤ z) :
      (∫ x, calibrationDensity q x * PathLaws.twoSidedBrownianCovariance x z) =
        (1 - Real.exp (-q * z)) / (2 * q) := by
    have h := (covariance_power_split q hq z hz 1 (by norm_num)).2.2
    simp only [pow_one] at h
    rw [h, (exp_first_interval q hq z).2]
    field_simp
    ring
  refine ⟨by simpa only [pow_one] using covariance_power_integrable q hq y 1, ?_⟩
  -- Reflect the negative half-line; zero is already included in the nonnegative case.
  rcases le_total 0 y with hy | hy
  · simpa only [abs_of_nonneg hy] using hpos y hy
  · have hr := (covariance_power_integral_reflect q hq y 1).2.2
    simp only [pow_one] at hr
    rw [← hr, hpos (-y) (neg_nonneg.mpr hy), abs_of_nonpos hy]

/-- The squared spatial covariance integral, including at the origin;
`SHE`, `lm:stat`, lane B repair 2. -/
theorem calibrationDensity_covariance_sq (q : ℝ) (hq : 0 < q) (y : ℝ) :
    Integrable (fun x => calibrationDensity q x * PathLaws.twoSidedBrownianCovariance x y ^ 2) ∧
      (∫ x, calibrationDensity q x * PathLaws.twoSidedBrownianCovariance x y ^ 2) =
        (1 - (1 + q * |y|) * Real.exp (-q * |y|)) / q ^ 2 := by
  have hpos (z : ℝ) (hz : 0 ≤ z) :
      (∫ x, calibrationDensity q x * PathLaws.twoSidedBrownianCovariance x z ^ 2) =
        (1 - (1 + q * z) * Real.exp (-q * z)) / q ^ 2 := by
    rw [(covariance_power_split q hq z hz 2 (by norm_num)).2.2,
      (exp_second_interval q hq z).2]
    field_simp
    ring
  refine ⟨covariance_power_integrable q hq y 2, ?_⟩
  rcases le_total 0 y with hy | hy
  · simpa only [abs_of_nonneg hy] using hpos y hy
  · rw [← (covariance_power_integral_reflect q hq y 2).2.2,
      hpos (-y) (neg_nonneg.mpr hy),
      abs_of_nonpos hy]

private theorem density_exp_moment (q p : ℝ) (hqp : 0 < q + p) (n : ℕ) :
    Integrable (fun y => calibrationDensity q y * |y| ^ n * Real.exp (-p * |y|)) ∧
      (∫ y, calibrationDensity q y * |y| ^ n * Real.exp (-p * |y|)) =
        q * (n.factorial : ℝ) / (q + p) ^ (n + 1) := by
  -- Multiplying by an exponential changes the rate from q to q+p.
  have hfun : (fun y => calibrationDensity q y * |y| ^ n * Real.exp (-p * |y|)) =
      (fun y => (q / 2) * (Real.exp (-(q + p) * |y|) * |y| ^ n)) := by
    funext y
    unfold calibrationDensity
    rw [show -(q + p) * |y| = -q * |y| + -p * |y| by ring, Real.exp_add]
    ring
  rw [hfun]
  obtain ⟨hi, he⟩ := exp_abs_moment (q + p) hqp n
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, he]
  ring

private theorem weighted_covariance_moment (q : ℝ) (hq : 0 < q) (n : ℕ) :
    (∀ y : ℝ, Integrable (fun x => calibrationDensity 1 x *
      PathLaws.twoSidedBrownianCovariance x y)) ∧
    Integrable (fun y => calibrationDensity q y * |y| ^ n *
      (∫ x, calibrationDensity 1 x * PathLaws.twoSidedBrownianCovariance x y)) ∧
      (∫ y, calibrationDensity q y * |y| ^ n *
        (∫ x, calibrationDensity 1 x * PathLaws.twoSidedBrownianCovariance x y)) =
        ((n.factorial : ℝ) / q ^ n - q * (n.factorial : ℝ) / (q + 1) ^ (n + 1)) / 2 := by
  refine ⟨fun y => (calibrationDensity_covariance 1 (by norm_num) y).1, ?_⟩
  have hfun : (fun y => calibrationDensity q y * |y| ^ n *
      (∫ x, calibrationDensity 1 x * PathLaws.twoSidedBrownianCovariance x y)) =
      (fun y => (calibrationDensity q y * |y| ^ n -
        calibrationDensity q y * |y| ^ n * Real.exp (-1 * |y|)) / 2) := by
    funext y
    rw [(calibrationDensity_covariance 1 (by norm_num) y).2]
    norm_num
    ring
  rw [hfun]
  obtain ⟨hi, he⟩ := density_moment q hq n
  obtain ⟨hie, hee⟩ := density_exp_moment q 1 (by linarith) n
  refine ⟨(hi.sub hie).div_const 2, ?_⟩
  rw [integral_div, integral_sub hi hie, he, hee]

/-- The contraction with two rate-one densities is one quarter;
`SHE`, `lm:stat`, lane B repair 2. -/
theorem calibration_wick_covariance :
    (∀ y : ℝ, Integrable (fun x => calibrationDensity 1 x *
      PathLaws.twoSidedBrownianCovariance x y)) ∧
    Integrable (fun y => calibrationDensity 1 y *
      (∫ x, calibrationDensity 1 x * PathLaws.twoSidedBrownianCovariance x y)) ∧
      (∫ y, calibrationDensity 1 y *
        (∫ x, calibrationDensity 1 x * PathLaws.twoSidedBrownianCovariance x y)) = 1 / 4 := by
  refine ⟨fun y => (calibrationDensity_covariance 1 (by norm_num) y).1, ?_⟩
  have h := (weighted_covariance_moment 1 (by norm_num) 0).2
  norm_num at h
  exact h

/-- The mixed rate-two and rate-one contraction is one sixth;
`SHE`, `lm:stat`, lane B repair 2. -/
theorem calibration_wick_mixed_covariance :
    (∀ y : ℝ, Integrable (fun x => calibrationDensity 1 x *
      PathLaws.twoSidedBrownianCovariance x y)) ∧
    Integrable (fun y => calibrationDensity 2 y *
      (∫ x, calibrationDensity 1 x * PathLaws.twoSidedBrownianCovariance x y)) ∧
      (∫ y, calibrationDensity 2 y *
        (∫ x, calibrationDensity 1 x * PathLaws.twoSidedBrownianCovariance x y)) = 1 / 6 := by
  refine ⟨fun y => (calibrationDensity_covariance 1 (by norm_num) y).1, ?_⟩
  have h := (weighted_covariance_moment 2 (by norm_num) 0).2
  norm_num at h
  exact h

/-- The contraction with an additional absolute time is three eighths;
`SHE`, `lm:stat`, lane B repair 2. -/
theorem calibration_wick_abs_covariance :
    (∀ y : ℝ, Integrable (fun x => calibrationDensity 1 x *
      PathLaws.twoSidedBrownianCovariance x y)) ∧
    Integrable (fun y => calibrationDensity 1 y * |y| *
      (∫ x, calibrationDensity 1 x * PathLaws.twoSidedBrownianCovariance x y)) ∧
      (∫ y, calibrationDensity 1 y * |y| *
        (∫ x, calibrationDensity 1 x * PathLaws.twoSidedBrownianCovariance x y)) = 3 / 8 := by
  refine ⟨fun y => (calibrationDensity_covariance 1 (by norm_num) y).1, ?_⟩
  have h := (weighted_covariance_moment 1 (by norm_num) 1).2
  norm_num at h
  exact h

private theorem density_exp (q p : ℝ) (hqp : 0 < q + p) :
    Integrable (fun y => calibrationDensity q y * Real.exp (-p * |y|)) ∧
      (∫ y, calibrationDensity q y * Real.exp (-p * |y|)) = q / (q + p) := by
  simpa only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    using density_exp_moment q p hqp 0

/-- The square of the integrated covariance has spatial mean one twelfth;
`SHE`, `lm:stat`, lane B repair 2. -/
theorem calibration_wick_mean_covariance_sq :
    (∀ y : ℝ, Integrable (fun x => calibrationDensity 1 x *
      PathLaws.twoSidedBrownianCovariance x y)) ∧
    Integrable (fun y => calibrationDensity 1 y *
      (∫ x, calibrationDensity 1 x * PathLaws.twoSidedBrownianCovariance x y) ^ 2) ∧
      (∫ y, calibrationDensity 1 y *
        (∫ x, calibrationDensity 1 x * PathLaws.twoSidedBrownianCovariance x y) ^ 2) =
          1 / 12 := by
  refine ⟨fun y => (calibrationDensity_covariance 1 (by norm_num) y).1, ?_⟩
  obtain ⟨hi, he⟩ := calibrationDensity_mass 1 (by norm_num)
  obtain ⟨hi₁, he₁⟩ := density_exp 1 1 (by norm_num)
  obtain ⟨hi₂, he₂⟩ := density_exp 1 2 (by norm_num)
  -- Expanding the square leaves the exponential rates one, two and three.
  have hfun : (fun y => calibrationDensity 1 y *
      (∫ x, calibrationDensity 1 x * PathLaws.twoSidedBrownianCovariance x y) ^ 2) =
      (fun y => (calibrationDensity 1 y -
        2 * (calibrationDensity 1 y * Real.exp (-1 * |y|)) +
        calibrationDensity 1 y * Real.exp (-2 * |y|)) / 4) := by
    funext y
    have hexp : Real.exp (-2 * |y|) = Real.exp (-1 * |y|) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [(calibrationDensity_covariance 1 (by norm_num) y).2, hexp]
    ring
  rw [hfun]
  have his : Integrable (fun y => calibrationDensity 1 y -
      2 * (calibrationDensity 1 y * Real.exp (-1 * |y|))) := hi.sub (hi₁.const_mul 2)
  refine ⟨(his.add hi₂).div_const 4, ?_⟩
  rw [integral_div, integral_add his hi₂,
    integral_sub hi (hi₁.const_mul 2), integral_const_mul, he, he₁, he₂]
  norm_num

/-- The spatial mean of the integrated squared covariance is one quarter;
`SHE`, `lm:stat`, lane B repair 2. -/
theorem calibration_wick_squared_covariance :
    (∀ y : ℝ, Integrable (fun x => calibrationDensity 1 x *
      PathLaws.twoSidedBrownianCovariance x y ^ 2)) ∧
    Integrable (fun y => calibrationDensity 1 y *
      (∫ x, calibrationDensity 1 x * PathLaws.twoSidedBrownianCovariance x y ^ 2)) ∧
      (∫ y, calibrationDensity 1 y *
        (∫ x, calibrationDensity 1 x * PathLaws.twoSidedBrownianCovariance x y ^ 2)) =
          1 / 4 := by
  refine ⟨fun y => (calibrationDensity_covariance_sq 1 (by norm_num) y).1, ?_⟩
  obtain ⟨hi, he⟩ := calibrationDensity_mass 1 (by norm_num)
  obtain ⟨hi₀, he₀⟩ := density_exp 1 1 (by norm_num)
  obtain ⟨hi₁, he₁⟩ := density_exp_moment 1 1 (by norm_num) 1
  simp only [pow_one] at hi₁ he₁
  -- The squared-kernel formula leaves the mass and first moment at rate two.
  have hfun : (fun y => calibrationDensity 1 y *
      (∫ x, calibrationDensity 1 x * PathLaws.twoSidedBrownianCovariance x y ^ 2)) =
      (fun y => calibrationDensity 1 y -
        calibrationDensity 1 y * Real.exp (-1 * |y|) -
        calibrationDensity 1 y * |y| * Real.exp (-1 * |y|)) := by
    funext y
    rw [(calibrationDensity_covariance_sq 1 (by norm_num) y).2]
    ring
  rw [hfun]
  have his : Integrable (fun y => calibrationDensity 1 y -
      calibrationDensity 1 y * Real.exp (-1 * |y|)) := hi.sub hi₀
  refine ⟨his.sub hi₁, ?_⟩
  rw [integral_sub his hi₁, integral_sub hi hi₀, he, he₀, he₁]
  norm_num

/-- The A-mass density in `SHE`, `lm:stat`, lane B repair 2. -/
theorem calibrationDensity_one (x : ℝ) :
    calibrationDensity 1 x = Real.exp (-|x|) / 2 := by
  simp only [calibrationDensity, neg_mul, one_mul]

/-- The C-mass density in `SHE`, `lm:stat`, lane B repair 2. -/
theorem calibrationDensity_two (x : ℝ) :
    calibrationDensity 2 x = Real.exp (-2 * |x|) := by
  unfold calibrationDensity
  ring

end KPZErgodicity.StationaryMean
