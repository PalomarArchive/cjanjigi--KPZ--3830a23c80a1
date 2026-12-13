module

public import GreensCDRP.Continuity.KCIsoNumericBasic
public import GreensCDRP.Continuity.KCIsoBstar

import Mathlib.Tactic

/-!
# KC-13d: the star inequality when `x*^ν > 1/2`

Interface of helper item KC-13d.
-/

public section

namespace GreensCDRP

theorem kc_iso_star_large {m : ℕ} {α ν σs : ℝ} (hα : 0 < α)
    (hν : ((m + 2 : ℕ) : ℝ) + α ≤ ν) (hσs : σs ∈ Set.Ioo 0 (α / ν))
    (hlarge : 1 / 2 < ((2 : ℝ) ^ (σs - α / ν)) ^ ν) :
    (2 : ℝ) ^ σs * max (((m + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ (m + 1)) ^ (1 / ν))
        (2 * ((((m + 2 : ℕ) : ℝ) / 2) * (3 / 2 : ℝ) ^ (m + 1)) ^ (1 / ν)) /
        (1 - ((2 : ℝ) ^ (σs - α / ν)) ^ ν) ^ (1 / ν) ≤
      (2 : ℝ) ^ (σs + 1) / (1 - (2 : ℝ) ^ (σs - α / ν)) +
        2 * (((m + 2 : ℕ) : ℝ) - 1) / (1 - (2 : ℝ) ^ (-(α / ν))) := by
  let x : ℝ := (2 : ℝ) ^ (σs - α / ν)
  let t : ℝ := 1 - x
  let l : ℝ := Real.log 2
  have hd : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by norm_num
  have hn : 1 ≤ ν := by linarith
  have hn0 : 0 < ν := by linarith
  have hl : 0 < l := Real.log_pos (by norm_num)
  have hx0 : 0 < x := Real.rpow_pos_of_pos (by norm_num) _
  have hx1 : x < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hσs.2)
  have ht : 0 < t := sub_pos.mpr hx1
  have hp : 1 / 2 < x ^ ν := hlarge
  have hb := one_sub_rpow_ge hx0 hx1 hn
  have hden : ν * t / 2 ≤ 1 - x ^ ν := by
    have hm := mul_le_mul_of_nonneg_right hp.le (by positivity : 0 ≤ ν * t)
    dsimp [t] at *
    nlinarith
  have hexp : Real.exp (-l) = 1 / 2 := by
    dsimp [l]
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hlog : -l < Real.log x * ν := by
    apply Real.exp_lt_exp.mp
    rw [hexp, ← Real.rpow_def_of_pos hx0]
    exact hp
  have hlog' : -(l / ν) < Real.log x := by
    rw [← neg_div]
    apply (div_lt_iff₀ hn0).mpr
    linarith
  have hxlow : 1 - l / ν ≤ x := by
    have he := Real.add_one_le_exp (-(l / ν))
    have he' := Real.exp_lt_exp.mpr hlog'
    rw [Real.exp_log hx0] at he'
    linarith
  have hzt : ν * t / l ≤ 1 := by
    apply (div_le_iff₀ hl).mpr
    have := (le_div_iff₀ hn0).mp (show t ≤ l / ν by dsimp [t]; linarith)
    nlinarith
  have hz0 : 0 < ν * t / l := by positivity
  have hr : 1 / ν ≤ 1 := (div_le_one hn0).mpr hn
  have hzpow : ν * t / l ≤ (ν * t / l) ^ (1 / ν) := by
    convert Real.rpow_le_rpow_of_exponent_ge hz0 hzt hr using 1
    rw [Real.rpow_one]
  have hroot : (l / 2) ^ (1 / ν) * (ν * t / l) ≤ (1 - x ^ ν) ^ (1 / ν) := by
    calc
      _ ≤ (l / 2) ^ (1 / ν) * (ν * t / l) ^ (1 / ν) :=
        mul_le_mul_of_nonneg_left hzpow (Real.rpow_pos_of_pos (by positivity) _).le
      _ = (ν * t / 2) ^ (1 / ν) := by
        rw [← Real.mul_rpow (by positivity) hz0.le]
        congr 1
        field_simp
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hden (by positivity)
  have hden0 : 0 < (1 - x ^ ν) ^ (1 / ν) := by
    apply Real.rpow_pos_of_pos
    have := Real.rpow_lt_one hx0.le hx1 hn0
    linarith
  have hB := kc_iso_Bstar_le (m := m) (ν := ν) (by linarith)
  have hmain :
      max (((m + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ (m + 1)) ^ (1 / ν))
        (2 * ((((m + 2 : ℕ) : ℝ) / 2) * (3 / 2 : ℝ) ^ (m + 1)) ^ (1 / ν)) /
        (1 - x ^ ν) ^ (1 / ν) ≤ 2 / t := by
    apply (div_le_iff₀ hden0).mpr
    have hm := mul_le_mul_of_nonneg_left hroot (by positivity : 0 ≤ 2 / t)
    have he : (2 / t) * ((l / 2) ^ (1 / ν) * (ν * t / l)) =
        2 * (ν / l) * (l / 2) ^ (1 / ν) := by field_simp
    rw [he] at hm
    exact hB.trans hm
  have hmul := mul_le_mul_of_nonneg_left hmain (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) σs).le
  have hy : 0 < 1 - (2 : ℝ) ^ (-(α / ν)) := by
    have := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (neg_neg_of_pos (div_pos hα hn0))
    linarith
  have hnon : 0 ≤ 2 * (((m + 2 : ℕ) : ℝ) - 1) / (1 - (2 : ℝ) ^ (-(α / ν))) := div_nonneg (mul_nonneg (by norm_num) (by linarith)) hy.le
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  change (2 : ℝ) ^ σs * _ / (1 - x ^ ν) ^ (1 / ν) ≤ (2 : ℝ) ^ σs * 2 / t + _
  calc
    _ = (2 : ℝ) ^ σs * (_ / (1 - x ^ ν) ^ (1 / ν)) := by ring
    _ ≤ (2 : ℝ) ^ σs * (2 / t) := hmul
    _ ≤ (2 : ℝ) ^ σs * 2 / t + _ := by rw [mul_div_assoc]; exact le_add_of_nonneg_right hnon


end GreensCDRP

end
