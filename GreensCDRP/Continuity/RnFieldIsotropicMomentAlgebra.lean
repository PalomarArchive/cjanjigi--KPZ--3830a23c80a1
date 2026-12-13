module

public import GreensCDRP.Continuity.RnFieldChartBounds
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
/-! # Real coefficient estimates for CDRP reciprocal moments

The coefficient calculations in `prop:rncont` and the same-order consequence
used in `cor:growth`. -/

@[expose] public section
namespace GreensCDRP.Continuity
open scoped ENNReal

/-- The five chart increments at order `q / θ₁`, raised to `θ₁`, have order `q`
with the source coefficient (`prop:nogapbd`(ii), `prop:rncont`). -/
lemma inv_real {q q₁ θ₁ Ci Cm T K B a0 a1 a2 a3 a4 : ℝ} (hq0 : 0 < q) (hqq : q ≤ q₁)
    (hq₁θ : q₁ * θ₁ = q) (hθ₁0 : 0 < θ₁) (hθ₁1 : θ₁ < 1) (hCi : 0 < Ci)
    (hCm : Cm = Ci ^ θ₁ + Ci) (hT : 1 ≤ T) (hK : 1 ≤ K) (hB : 1 ≤ B) :
    (Ci * Real.exp (Ci * B ^ 4 * T) * (K ^ q₁ * ((2 * T) ^ (q₁ / 14) * |a3| ^ (q₁ / 14) +
      (2 * T) ^ (q₁ / 14) * |a4| ^ (q₁ / 14)) + (2 * K) ^ (q₁ / 2) * |a0| ^ (q₁ / 2) +
      (2 * K) ^ (q₁ / 2) * |a1| ^ (q₁ / 2) + (2 * B) ^ q₁ * |a2| ^ q₁)) ^ θ₁ ≤
    Cm * Real.exp (Cm * B ^ 4 * T) * ((2 * T) ^ q * (2 * K) ^ q * (2 * B) ^ q) *
      (|a0| ^ (q / 2) + |a1| ^ (q / 2) + |a2| ^ q + |a3| ^ (q / 14) + |a4| ^ (q / 14)) := by
  have hT2 : 1 ≤ 2 * T := by linarith
  have hK2 : 1 ≤ 2 * K := by linarith
  have hB2 : 1 ≤ 2 * B := by linarith
  have hq₁0 : 0 < q₁ := by linarith
  set L₁ : ℝ := (2 * T) ^ q₁ * (2 * K) ^ q₁ * (2 * B) ^ q₁ with hL₁
  set S₁ : ℝ := |a0| ^ (q₁ / 2) + |a1| ^ (q₁ / 2) + |a2| ^ q₁ + |a3| ^ (q₁ / 14) +
    |a4| ^ (q₁ / 14) with hS₁
  have hL₁0 : 0 ≤ L₁ := by positivity
  have hS₁0 : 0 ≤ S₁ := by positivity
  have hE0 : 0 ≤ Real.exp (Ci * B ^ 4 * T) := Real.exp_nonneg _
  -- Bound each coordinate coefficient by the common chart factor.
  have l1 : K ^ q₁ * (2 * T) ^ (q₁ / 14) ≤ L₁ := by
    have a1' : (2 * T) ^ (q₁ / 14) ≤ (2 * T) ^ q₁ :=
      Real.rpow_le_rpow_of_exponent_le hT2 (by linarith)
    have a2' : K ^ q₁ ≤ (2 * K) ^ q₁ := Real.rpow_le_rpow (by linarith) (by linarith) hq₁0.le
    have a3' : 1 ≤ (2 * B) ^ q₁ := Real.one_le_rpow hB2 hq₁0.le
    calc K ^ q₁ * (2 * T) ^ (q₁ / 14) ≤ (2 * K) ^ q₁ * (2 * T) ^ q₁ :=
          mul_le_mul a2' a1' (by positivity) (by positivity)
      _ = (2 * T) ^ q₁ * (2 * K) ^ q₁ * 1 := by ring
      _ ≤ L₁ := mul_le_mul_of_nonneg_left a3' (by positivity)
  have l2 : (2 * K) ^ (q₁ / 2) ≤ L₁ := by
    have a1' : (2 * K) ^ (q₁ / 2) ≤ (2 * K) ^ q₁ :=
      Real.rpow_le_rpow_of_exponent_le hK2 (by linarith)
    have a2' : 1 ≤ (2 * T) ^ q₁ := Real.one_le_rpow hT2 hq₁0.le
    have a3' : 1 ≤ (2 * B) ^ q₁ := Real.one_le_rpow hB2 hq₁0.le
    calc (2 * K) ^ (q₁ / 2) ≤ 1 * (2 * K) ^ q₁ * 1 := by rw [one_mul, mul_one]; exact a1'
      _ ≤ L₁ := by
        rw [hL₁]
        exact mul_le_mul (mul_le_mul_of_nonneg_right a2' (by positivity)) a3' (by norm_num)
          (by positivity)
  have l3 : (2 * B) ^ q₁ ≤ L₁ := by
    have a2' : 1 ≤ (2 * T) ^ q₁ := Real.one_le_rpow hT2 hq₁0.le
    have a3' : 1 ≤ (2 * K) ^ q₁ := Real.one_le_rpow hK2 hq₁0.le
    calc (2 * B) ^ q₁ = 1 * 1 * (2 * B) ^ q₁ := by ring
      _ ≤ L₁ := by
        rw [hL₁]
        exact mul_le_mul_of_nonneg_right (mul_le_mul a2' a3' (by norm_num) (by positivity))
          (by positivity)
  have n0 : 0 ≤ |a0| ^ (q₁ / 2) := by positivity
  have n1 : 0 ≤ |a1| ^ (q₁ / 2) := by positivity
  have n2 : 0 ≤ |a2| ^ q₁ := by positivity
  have n3 : 0 ≤ |a3| ^ (q₁ / 14) := by positivity
  have n4 : 0 ≤ |a4| ^ (q₁ / 14) := by positivity
  have m3 := mul_le_mul_of_nonneg_right l1 n3
  have m4 := mul_le_mul_of_nonneg_right l1 n4
  have m0 := mul_le_mul_of_nonneg_right l2 n0
  have m1 := mul_le_mul_of_nonneg_right l2 n1
  have m2 := mul_le_mul_of_nonneg_right l3 n2
  have hin : K ^ q₁ * ((2 * T) ^ (q₁ / 14) * |a3| ^ (q₁ / 14) +
        (2 * T) ^ (q₁ / 14) * |a4| ^ (q₁ / 14)) + (2 * K) ^ (q₁ / 2) * |a0| ^ (q₁ / 2) +
      (2 * K) ^ (q₁ / 2) * |a1| ^ (q₁ / 2) + (2 * B) ^ q₁ * |a2| ^ q₁ ≤ L₁ * S₁ := by
    rw [hS₁]; linarith
  have hin0 : 0 ≤ K ^ q₁ * ((2 * T) ^ (q₁ / 14) * |a3| ^ (q₁ / 14) +
        (2 * T) ^ (q₁ / 14) * |a4| ^ (q₁ / 14)) + (2 * K) ^ (q₁ / 2) * |a0| ^ (q₁ / 2) +
      (2 * K) ^ (q₁ / 2) * |a1| ^ (q₁ / 2) + (2 * B) ^ q₁ * |a2| ^ q₁ := by positivity
  have hstep1 := Real.rpow_le_rpow (mul_nonneg (mul_nonneg hCi.le hE0) hin0)
    (mul_le_mul_of_nonneg_left hin (mul_nonneg hCi.le hE0)) hθ₁0.le
  refine hstep1.trans ?_
  -- Raising to `θ₁` restores the moment order `q`.
  have hL₁θ : L₁ ^ θ₁ = (2 * T) ^ q * (2 * K) ^ q * (2 * B) ^ q := by
    have hpw : ∀ x : ℝ, 0 ≤ x → (x ^ q₁) ^ θ₁ = x ^ q := fun x hx => by
      rw [← Real.rpow_mul hx, hq₁θ]
    rw [hL₁, Real.mul_rpow (x := (2 * T) ^ q₁ * (2 * K) ^ q₁) (y := (2 * B) ^ q₁)
        (by positivity) (by positivity),
      Real.mul_rpow (x := (2 * T) ^ q₁) (y := (2 * K) ^ q₁) (by positivity) (by positivity),
      hpw _ (by positivity), hpw _ (by positivity), hpw _ (by positivity)]
  -- Concavity separates the coordinate increments.
  have hSθ : S₁ ^ θ₁ ≤
      |a0| ^ (q / 2) + |a1| ^ (q / 2) + |a2| ^ q + |a3| ^ (q / 14) + |a4| ^ (q / 14) := by
    have h := sum_five_rpow_le hθ₁0.le hθ₁1.le n0 n1 n2 n3 n4
    have hpw : ∀ (x c : ℝ), (|x| ^ (q₁ * c)) ^ θ₁ = |x| ^ (q * c) := fun x c => by
      rw [← Real.rpow_mul (abs_nonneg x), ← hq₁θ]; ring_nf
    have e0 := hpw a0 (1 / 2)
    have e1 := hpw a1 (1 / 2)
    have e2 := hpw a2 1
    have e3 := hpw a3 (1 / 14)
    have e4 := hpw a4 (1 / 14)
    simp only [mul_one, mul_one_div] at e0 e1 e2 e3 e4
    rw [e0, e1, e2, e3, e4] at h
    rw [hS₁]
    exact h
  -- Absorb the positive-moment coefficient into the exponential.
  have hexp : Real.exp (Ci * B ^ 4 * T) ^ θ₁ ≤ Real.exp (Cm * B ^ 4 * T) := by
    rw [← Real.exp_mul]
    apply Real.exp_le_exp.mpr
    have hBT : 0 ≤ B ^ 4 * T := by positivity
    have h1 : Ci * θ₁ ≤ Cm := by
      rw [hCm]; nlinarith [Real.rpow_nonneg hCi.le θ₁]
    calc Ci * B ^ 4 * T * θ₁ = (Ci * θ₁) * (B ^ 4 * T) := by ring
      _ ≤ Cm * (B ^ 4 * T) := mul_le_mul_of_nonneg_right h1 hBT
      _ = Cm * B ^ 4 * T := by ring
  have hCiθ : Ci ^ θ₁ ≤ Cm := by rw [hCm]; linarith
  rw [Real.mul_rpow (x := Ci * Real.exp (Ci * B ^ 4 * T)) (y := L₁ * S₁)
      (mul_nonneg hCi.le hE0) (mul_nonneg hL₁0 hS₁0),
    Real.mul_rpow (x := Ci) (y := Real.exp (Ci * B ^ 4 * T)) hCi.le hE0,
    Real.mul_rpow (x := L₁) (y := S₁) hL₁0 hS₁0, hL₁θ]
  have hCm0 : 0 ≤ Cm := by rw [hCm]; positivity
  calc Ci ^ θ₁ * Real.exp (Ci * B ^ 4 * T) ^ θ₁ *
        ((2 * T) ^ q * (2 * K) ^ q * (2 * B) ^ q * S₁ ^ θ₁)
      ≤ Cm * Real.exp (Cm * B ^ 4 * T) * ((2 * T) ^ q * (2 * K) ^ q * (2 * B) ^ q *
        (|a0| ^ (q / 2) + |a1| ^ (q / 2) + |a2| ^ q + |a3| ^ (q / 14) + |a4| ^ (q / 14))) :=
        mul_le_mul (mul_le_mul hCiθ hexp (by positivity) hCm0)
          (mul_le_mul_of_nonneg_left hSθ (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring

/-- The four fixed-temperature increments retain their temperature and chart factors
after raising to `θ₁` (`prop:nogapbd`(ii), `prop:rncont`). -/
lemma inv_real_fixed {q q₁ θ₁ Ci T K b a0 a1 a2 a3 : ℝ} (hq0 : 0 < q) (hqq : q ≤ q₁)
    (hq₁θ : q₁ * θ₁ = q) (hθ₁0 : 0 < θ₁) (hθ₁1 : θ₁ < 1) (hCi : 0 ≤ Ci) (hb : 0 ≤ b)
    (hT : 1 ≤ T) (hK : 1 ≤ K) :
    (Ci * b ^ q₁ * (T ^ (7 * q₁ / 4) * K ^ q₁ * ((2 * T) ^ (q₁ / 14) * |a2| ^ (q₁ / 14) +
      (2 * T) ^ (q₁ / 14) * |a3| ^ (q₁ / 14)) + (2 * K) ^ (q₁ / 2) * |a0| ^ (q₁ / 2) +
      (2 * K) ^ (q₁ / 2) * |a1| ^ (q₁ / 2))) ^ θ₁ ≤
    Ci ^ θ₁ * b ^ q * (2 ^ q * T ^ (2 * q) * K ^ q) *
      (|a0| ^ (q / 2) + |a1| ^ (q / 2) + |a2| ^ (q / 14) + |a3| ^ (q / 14)) := by
  have hq₁0 : 0 < q₁ := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hK0 : 0 ≤ K := by linarith
  set L₁ : ℝ := 2 ^ q₁ * T ^ (2 * q₁) * K ^ q₁ with hL₁
  set S₁ : ℝ := |a0| ^ (q₁ / 2) + |a1| ^ (q₁ / 2) + |a2| ^ (q₁ / 14) + |a3| ^ (q₁ / 14)
    with hS₁
  have hL₁0 : 0 ≤ L₁ := by positivity
  have hS₁0 : 0 ≤ S₁ := by positivity
  -- Bound each coordinate coefficient by the common chart factor.
  have l1 : T ^ (7 * q₁ / 4) * K ^ q₁ * (2 * T) ^ (q₁ / 14) ≤ L₁ := by
    rw [Real.mul_rpow (by norm_num) hT0, hL₁]
    have a1 : (2 : ℝ) ^ (q₁ / 14) ≤ 2 ^ q₁ :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have a2 : T ^ (7 * q₁ / 4) * T ^ (q₁ / 14) ≤ T ^ (2 * q₁) := by
      rw [← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le hT (by linarith)
    calc T ^ (7 * q₁ / 4) * K ^ q₁ * (2 ^ (q₁ / 14) * T ^ (q₁ / 14))
        = 2 ^ (q₁ / 14) * (T ^ (7 * q₁ / 4) * T ^ (q₁ / 14)) * K ^ q₁ := by ring
      _ ≤ 2 ^ q₁ * T ^ (2 * q₁) * K ^ q₁ :=
        mul_le_mul_of_nonneg_right (mul_le_mul a1 a2 (by positivity) (by positivity))
          (by positivity)
  have l2 : (2 * K) ^ (q₁ / 2) ≤ L₁ := by
    rw [Real.mul_rpow (by norm_num) hK0, hL₁]
    have a1 : (2 : ℝ) ^ (q₁ / 2) ≤ 2 ^ q₁ :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have a2 : K ^ (q₁ / 2) ≤ K ^ q₁ := Real.rpow_le_rpow_of_exponent_le hK (by linarith)
    have a3 : 1 ≤ T ^ (2 * q₁) := Real.one_le_rpow hT (by positivity)
    calc 2 ^ (q₁ / 2) * K ^ (q₁ / 2) ≤ 2 ^ q₁ * 1 * K ^ q₁ :=
          by rw [mul_one]; exact mul_le_mul a1 a2 (by positivity) (by positivity)
      _ ≤ 2 ^ q₁ * T ^ (2 * q₁) * K ^ q₁ := by gcongr
  have n0 : 0 ≤ |a0| ^ (q₁ / 2) := by positivity
  have n1 : 0 ≤ |a1| ^ (q₁ / 2) := by positivity
  have n2 : 0 ≤ |a2| ^ (q₁ / 14) := by positivity
  have n3 : 0 ≤ |a3| ^ (q₁ / 14) := by positivity
  have m2 := mul_le_mul_of_nonneg_right l1 n2
  have m3 := mul_le_mul_of_nonneg_right l1 n3
  have m0 := mul_le_mul_of_nonneg_right l2 n0
  have m1 := mul_le_mul_of_nonneg_right l2 n1
  have hin : T ^ (7 * q₁ / 4) * K ^ q₁ * ((2 * T) ^ (q₁ / 14) * |a2| ^ (q₁ / 14) +
        (2 * T) ^ (q₁ / 14) * |a3| ^ (q₁ / 14)) + (2 * K) ^ (q₁ / 2) * |a0| ^ (q₁ / 2) +
      (2 * K) ^ (q₁ / 2) * |a1| ^ (q₁ / 2) ≤ L₁ * S₁ := by
    rw [hS₁]; linarith
  have hin0 : 0 ≤ T ^ (7 * q₁ / 4) * K ^ q₁ * ((2 * T) ^ (q₁ / 14) * |a2| ^ (q₁ / 14) +
        (2 * T) ^ (q₁ / 14) * |a3| ^ (q₁ / 14)) + (2 * K) ^ (q₁ / 2) * |a0| ^ (q₁ / 2) +
      (2 * K) ^ (q₁ / 2) * |a1| ^ (q₁ / 2) := by positivity
  have hCb : 0 ≤ Ci * b ^ q₁ := by positivity
  have hstep1 := Real.rpow_le_rpow (mul_nonneg hCb hin0)
    (mul_le_mul_of_nonneg_left hin hCb) hθ₁0.le
  refine hstep1.trans ?_
  have hpw : ∀ x : ℝ, 0 ≤ x → (x ^ q₁) ^ θ₁ = x ^ q := fun x hx => by
    rw [← Real.rpow_mul hx, hq₁θ]
  have hTT : (T ^ (2 * q₁)) ^ θ₁ = T ^ (2 * q) := by
    rw [← Real.rpow_mul hT0, mul_assoc, hq₁θ]
  -- Raising to `θ₁` restores the moment order `q`.
  have hL₁θ : L₁ ^ θ₁ = 2 ^ q * T ^ (2 * q) * K ^ q := by
    rw [hL₁, Real.mul_rpow (x := 2 ^ q₁ * T ^ (2 * q₁)) (y := K ^ q₁) (by positivity)
        (by positivity),
      Real.mul_rpow (x := (2 : ℝ) ^ q₁) (y := T ^ (2 * q₁)) (by positivity) (by positivity),
      hpw 2 (by norm_num), hpw K hK0, hTT]
  -- Concavity separates the coordinate increments.
  have hSθ : S₁ ^ θ₁ ≤ |a0| ^ (q / 2) + |a1| ^ (q / 2) + |a2| ^ (q / 14) + |a3| ^ (q / 14) := by
    have h := sum_four_rpow_le hθ₁0.le hθ₁1.le n0 n1 n2 n3
    have hpw' : ∀ (x c : ℝ), (|x| ^ (q₁ * c)) ^ θ₁ = |x| ^ (q * c) := fun x c => by
      rw [← Real.rpow_mul (abs_nonneg x), ← hq₁θ]; ring_nf
    have e0 := hpw' a0 (1 / 2)
    have e1 := hpw' a1 (1 / 2)
    have e2 := hpw' a2 (1 / 14)
    have e3 := hpw' a3 (1 / 14)
    simp only [mul_one_div] at e0 e1 e2 e3
    rw [e0, e1, e2, e3] at h
    rw [hS₁]
    exact h
  rw [Real.mul_rpow (x := Ci * b ^ q₁) (y := L₁ * S₁) hCb (mul_nonneg hL₁0 hS₁0),
    Real.mul_rpow (x := Ci) (y := b ^ q₁) hCi (by positivity),
    Real.mul_rpow (x := L₁) (y := S₁) hL₁0 hS₁0, hL₁θ, hpw b hb]
  calc Ci ^ θ₁ * b ^ q * (2 ^ q * T ^ (2 * q) * K ^ q * S₁ ^ θ₁)
      ≤ Ci ^ θ₁ * b ^ q * (2 ^ q * T ^ (2 * q) * K ^ q *
        (|a0| ^ (q / 2) + |a1| ^ (q / 2) + |a2| ^ (q / 14) + |a3| ^ (q / 14))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSθ (by positivity))
          (by positivity)
    _ = _ := by ring

/-- The joint reciprocal coefficient is absorbed into the exponential and spatial
factors at the same moment order (`prop:rncont`, `cor:growth`). -/
lemma isotropic_moment_coefficient_le {p Cm Ck T K B : ℝ} (hp : 2 ≤ p) (hCm : 0 ≤ Cm) (hCk : 0 ≤ Ck)
    (hT : 1 ≤ T) (hK : 1 ≤ K) (hB : 1 ≤ B) :
    Cm * Real.exp (Cm * B ^ 4 * T) * ((2 * T) ^ p * (2 * K) ^ p * (2 * B) ^ p) * Ck ≤
      (Cm * Ck * 8 ^ p * 2 + Cm + 1) *
        Real.exp ((Cm * Ck * 8 ^ p * 2 + Cm + 1) * B ^ (2 * p) * T ^ (p / 2)) *
          K ^ (5 * p / 2) := by
  have hp0 : 0 < p := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hK0 : 0 ≤ K := by linarith
  set u : ℝ := B ^ (2 * p) * T ^ (p / 2) with hu
  have hu0 : 0 ≤ u := by positivity
  -- Dominate the time and temperature powers by the target exponential scale.
  have hB4 : B ^ 4 ≤ B ^ (2 * p) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hB (by push_cast; linarith)
  have hT1 : T ≤ T ^ (p / 2) := by
    conv_lhs => rw [← Real.rpow_one T]
    exact Real.rpow_le_rpow_of_exponent_le hT (by linarith)
  have hBT : B ^ 4 * T ≤ u := mul_le_mul hB4 hT1 hT0 (by positivity)
  have hTB : T ^ p * B ^ p ≤ u ^ 2 := by
    have e1 : (T ^ (p / 2)) ^ 2 = T ^ p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0]; congr 1; push_cast; ring
    have e2 : (B ^ (2 * p)) ^ 2 = B ^ (4 * p) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB0]; congr 1; push_cast; ring
    have e3 : B ^ p ≤ B ^ (4 * p) := Real.rpow_le_rpow_of_exponent_le hB (by linarith)
    rw [hu, mul_pow, e1, e2, mul_comm (T ^ p)]
    exact mul_le_mul_of_nonneg_right e3 (by positivity)
  have hexp2 : u ^ 2 ≤ 2 * Real.exp u := by
    have h := Real.pow_div_factorial_le_exp u hu0 2
    norm_num [Nat.factorial] at h
    linarith
  have hTB' : T ^ p * B ^ p ≤ 2 * Real.exp u := hTB.trans hexp2
  have hK5 : K ^ p ≤ K ^ (5 * p / 2) := Real.rpow_le_rpow_of_exponent_le hK (by linarith)
  -- Collect the three chart scalings before absorbing their polynomial factors.
  have hLeq : (2 * T) ^ p * (2 * K) ^ p * (2 * B) ^ p = 8 ^ p * (T ^ p * B ^ p) * K ^ p := by
    rw [Real.mul_rpow (by norm_num) hT0, Real.mul_rpow (by norm_num) hK0,
      Real.mul_rpow (by norm_num) hB0]
    have h8 : (8 : ℝ) ^ p = 2 ^ p * 2 ^ p * 2 ^ p := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num),
        ← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    rw [h8]
    ring
  set X : ℝ := Cm * Ck * 8 ^ p * 2 + Cm + 1 with hX
  have hX1 : Cm * Ck * 8 ^ p * 2 ≤ X := by rw [hX]; linarith
  have hCX : Cm + 1 ≤ X := by
    have : 0 ≤ Cm * Ck * 8 ^ p * 2 := by positivity
    rw [hX]; linarith
  have hE : Real.exp (Cm * B ^ 4 * T) ≤ Real.exp (Cm * u) := by
    apply Real.exp_le_exp.mpr
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hBT hCm
  have hE2 : Real.exp (Cm * u) * Real.exp u ≤ Real.exp (X * u) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right hCX hu0
    linarith
  rw [hLeq]
  calc Cm * Real.exp (Cm * B ^ 4 * T) * (8 ^ p * (T ^ p * B ^ p) * K ^ p) * Ck
      ≤ Cm * Real.exp (Cm * u) * (8 ^ p * (2 * Real.exp u) * K ^ (5 * p / 2)) * Ck := by
        apply mul_le_mul_of_nonneg_right _ hCk
        apply mul_le_mul (mul_le_mul_of_nonneg_left hE hCm) _ (by positivity) (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hTB' (by positivity)) hK5 (by positivity)
          (by positivity)
    _ = (Cm * Ck * 8 ^ p * 2) * (Real.exp (Cm * u) * Real.exp u) * K ^ (5 * p / 2) := by ring
    _ ≤ X * Real.exp (X * u) * K ^ (5 * p / 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hX1 hE2 (by positivity) (by positivity))
          (by positivity)
    _ = _ := by rw [hu]; ring_nf

end GreensCDRP.Continuity
end
