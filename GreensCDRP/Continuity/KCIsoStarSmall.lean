module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic


/-!
# KC-13b: the star inequality when `x*^ν ≤ 1/2`

Interface of helper item KC-13b. `d = m + 2`, `x* = 2^{σs - α/ν}`, `y = 2^{-α/ν}`,
`B* = max (d (2^{d-1})^{1/ν}) (2 ((d/2)(3/2)^{d-1})^{1/ν})`.
-/

public section

namespace GreensCDRP

theorem kc_iso_star_small {m : ℕ} {α ν σs : ℝ} (hα : 0 < α)
    (hν : ((m + 2 : ℕ) : ℝ) + α ≤ ν) (hσs : σs ∈ Set.Ioo 0 (α / ν))
    (hsmall : ((2 : ℝ) ^ (σs - α / ν)) ^ ν ≤ 1 / 2) :
    (2 : ℝ) ^ σs * max (((m + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ (m + 1)) ^ (1 / ν))
        (2 * ((((m + 2 : ℕ) : ℝ) / 2) * (3 / 2 : ℝ) ^ (m + 1)) ^ (1 / ν)) /
        (1 - ((2 : ℝ) ^ (σs - α / ν)) ^ ν) ^ (1 / ν) ≤
      (2 : ℝ) ^ (σs + 1) / (1 - (2 : ℝ) ^ (σs - α / ν)) +
        2 * (((m + 2 : ℕ) : ℝ) - 1) / (1 - (2 : ℝ) ^ (-(α / ν))) := by
  let d : ℝ := ((m + 2 : ℕ) : ℝ)
  let x : ℝ := (2 : ℝ) ^ (σs - α / ν)
  let y : ℝ := (2 : ℝ) ^ (-(α / ν))
  let D : ℝ := 1 - x ^ ν
  have hd : 2 ≤ d := by dsimp [d]; norm_num
  have hv : 0 < ν := by change d + α ≤ ν at hν; linarith
  have hdv : d ≤ ν := by change d + α ≤ ν at hν; linarith
  have ht : 0 ≤ 1 / ν := le_of_lt (one_div_pos.mpr hv)
  have ha1 : α / ν ≤ 1 := (div_le_one hv).mpr (by linarith)
  have hs1 : σs ≤ 1 := le_trans (le_of_lt hσs.2) ha1
  have hx0 : 0 < x := Real.rpow_pos_of_pos (by norm_num) _
  have hx1 : x < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [hσs.2])
  have hy1 : y < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr (div_pos hα hv))
  have hyhalf : (1 / 2 : ℝ) ≤ y := by
    have H := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) (show (-1 : ℝ) ≤ -(α / ν) by linarith)
    norm_num [y, Real.rpow_neg_one] at H ⊢
    exact H
  have hDhalf : (1 / 2 : ℝ) ≤ D := by change x ^ ν ≤ 1 / 2 at hsmall; dsimp [D]; linarith
  have hDpos : 0 < D := by linarith
  have hDp : 0 < D ^ (1 / ν) := Real.rpow_pos_of_pos hDpos _
  have hpow : (2 : ℝ) ^ (m + 1) / D ≤ (2 : ℝ) ^ (m + 2) := by
    apply (div_le_iff₀ hDpos).mpr
    rw [show m + 2 = (m + 1) + 1 by omega, pow_succ (2 : ℝ) (m + 1)]
    nlinarith only [hDhalf, pow_pos (show (0 : ℝ) < 2 by norm_num) (m + 1)]
  have hfirst : d * ((2 : ℝ) ^ (m + 1)) ^ (1 / ν) / D ^ (1 / ν) ≤ 2 * d := by
    have H := Real.rpow_le_rpow (by positivity : 0 ≤ (2 : ℝ) ^ (m + 1) / D) hpow ht
    rw [Real.div_rpow (by positivity) (le_of_lt hDpos)] at H
    have H2 : ((2 : ℝ) ^ (m + 2)) ^ (1 / ν) ≤ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have H3 : ((m + 2 : ℕ) : ℝ) * (1 / ν) ≤ 1 := by
        change d * (1 / ν) ≤ 1
        rw [← div_eq_mul_one_div]
        exact (div_le_one hv).mpr hdv
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) H3
    have H4 := mul_le_mul_of_nonneg_left (le_trans H H2) (by linarith : 0 ≤ d)
    simpa only [mul_div_assoc, mul_comm d 2] using H4
  have hk : d * (3 / 2 : ℝ) ^ (m + 1) ≤ d ^ ν := by
    have H1 : (3 / 2 : ℝ) ^ (m + 1) ≤ d ^ (m + 1) :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    have H2 : d * (3 / 2 : ℝ) ^ (m + 1) ≤ d ^ (m + 2) := by
      have H := mul_le_mul_of_nonneg_left H1 (by linarith : 0 ≤ d)
      simpa only [pow_succ, mul_comm d] using H
    have H3 : d ^ (m + 2) ≤ d ^ ν := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hdv
    exact le_trans H2 H3
  have hkD : (d / 2 * (3 / 2 : ℝ) ^ (m + 1)) / D ≤ d ^ ν := by
    apply (div_le_iff₀ hDpos).mpr
    have hn : 0 ≤ d ^ ν := Real.rpow_nonneg (by linarith) _
    nlinarith only [hk, hDhalf, hn]
  have hsecond : 2 * (d / 2 * (3 / 2 : ℝ) ^ (m + 1)) ^ (1 / ν) / D ^ (1 / ν) ≤ 2 * d := by
    have H := Real.rpow_le_rpow (by positivity : 0 ≤ (d / 2 * (3 / 2 : ℝ) ^ (m + 1)) / D) hkD ht
    rw [Real.div_rpow (by positivity) (le_of_lt hDpos), ← Real.rpow_mul (by linarith : 0 ≤ d), mul_one_div_cancel hv.ne', Real.rpow_one] at H
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left H (show (0 : ℝ) ≤ 2 by norm_num)
  have hmax : max (d * ((2 : ℝ) ^ (m + 1)) ^ (1 / ν))
      (2 * (d / 2 * (3 / 2 : ℝ) ^ (m + 1)) ^ (1 / ν)) / D ^ (1 / ν) ≤ 2 * d := by
    apply (div_le_iff₀ hDp).mpr
    apply max_le
    · exact (div_le_iff₀ hDp).mp hfirst
    · exact (div_le_iff₀ hDp).mp hsecond
  have hz : 0 ≤ (2 : ℝ) ^ σs := Real.rpow_nonneg (by norm_num) _
  have hz2 : (2 : ℝ) ^ σs ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hs1
  have hr1 : (2 : ℝ) ^ (σs + 1) ≤ (2 : ℝ) ^ (σs + 1) / (1 - x) := by
    apply (le_div_iff₀ (by linarith : 0 < 1 - x)).mpr
    have H := mul_nonneg (Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (σs + 1)) hx0.le
    nlinarith only [H]
  have hr2 : 4 * (d - 1) ≤ 2 * (d - 1) / (1 - y) := by
    apply (le_div_iff₀ (by linarith : 0 < 1 - y)).mpr
    nlinarith only [hyhalf, hd]
  have hr : (2 : ℝ) ^ σs * (2 * d) ≤
      (2 : ℝ) ^ (σs + 1) / (1 - x) + 2 * (d - 1) / (1 - y) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
    rw [Real.rpow_add (by norm_num), Real.rpow_one] at hr1
    have H := mul_nonneg (by linarith : 0 ≤ d - 1) (sub_nonneg.mpr hz2)
    nlinarith only [hr1, hr2, H]
  change (2 : ℝ) ^ σs * max (d * ((2 : ℝ) ^ (m + 1)) ^ (1 / ν))
    (2 * (d / 2 * (3 / 2 : ℝ) ^ (m + 1)) ^ (1 / ν)) / D ^ (1 / ν) ≤ _
  rw [mul_div_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left hmax hz) hr


end GreensCDRP

end
