module

public import GreensCDRP.Continuity.KCIsoNumericBasic

import Mathlib.Tactic

/-!
# Bounding `B*` in the isotropic Kolmogorov–Chentsov constant

For `ν ≥ d`, multiply both terms in `B*` by `2^{1/ν}` and bound each by `2d ≤ 2ν`.
The logarithmic expression dominates this same quantity after multiplication,
giving a uniform direct comparison for `kolm-c-4`.
-/

@[expose] public section

namespace GreensCDRP

/-- A uniform bound on `B*` for the isotropic constant in `kolm-c-4`, when `ν ≥ d`. -/
theorem kc_iso_Bstar_le {m : ℕ} {ν : ℝ} (hν : ((m + 2 : ℕ) : ℝ) ≤ ν) :
    max (((m + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ (m + 1)) ^ (1 / ν))
        (2 * ((((m + 2 : ℕ) : ℝ) / 2) * (3 / 2 : ℝ) ^ (m + 1)) ^ (1 / ν)) ≤
      2 * (ν / Real.log 2) * (Real.log 2 / 2) ^ (1 / ν) := by
  let d : ℝ := (m + 2 : ℕ)
  have hd : 2 ≤ d := by dsimp [d]; norm_num
  have hdν : d ≤ ν := hν
  have hν0 : 0 < ν := by linarith
  have ht0 : 0 ≤ 1 / ν := (one_div_pos.mpr hν0).le
  have ht1 : 1 / ν ≤ 1 := (div_le_one hν0).mpr (by linarith)
  have hdt : d * (1 / ν) ≤ 1 := by
    rw [mul_one_div]
    exact (div_le_one hν0).mpr hdν
  have hq : 0 < (2 : ℝ) ^ (1 / ν) := Real.rpow_pos_of_pos (by norm_num) _
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl1 : Real.log 2 ≤ 1 := by
    convert Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) using 1; norm_num
  have hlpow : Real.log 2 ≤ (Real.log 2) ^ (1 / ν) := by
    convert Real.rpow_le_rpow_of_exponent_ge hl hl1 ht1 using 1
    rw [Real.rpow_one]
  -- After multiplying by `2^{1/ν}`, the target dominates `2ν`.
  have hrhs : 2 * ν ≤
      (2 * (ν / Real.log 2) * (Real.log 2 / 2) ^ (1 / ν)) *
        (2 : ℝ) ^ (1 / ν) := by
    have he : (Real.log 2 / 2) ^ (1 / ν) * (2 : ℝ) ^ (1 / ν) =
        (Real.log 2) ^ (1 / ν) := by
      rw [← Real.mul_rpow (by positivity) (by norm_num)]
      congr 1
      ring
    rw [mul_assoc, he]
    have hm := mul_le_mul_of_nonneg_left hlpow (by positivity : 0 ≤ 2 * (ν / Real.log 2))
    have he : 2 * (ν / Real.log 2) * Real.log 2 = 2 * ν := by
      field_simp
    rw [he] at hm
    exact hm
  -- Each term in the maximum, with the same multiplier, is at most `2d`.
  have hfirst : (d * ((2 : ℝ) ^ (m + 1)) ^ (1 / ν)) *
      (2 : ℝ) ^ (1 / ν) ≤ 2 * d := by
    rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num)]
    have he : ((m + 1 : ℕ) : ℝ) * (1 / ν) + 1 / ν = d * (1 / ν) := by
      dsimp [d]
      push_cast
      ring
    rw [he]
    have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hdt
    rw [Real.rpow_one] at hp
    nlinarith only [hp, hd]
  have hbase : d * (3 / 2 : ℝ) ^ (m + 1) ≤ d ^ (m + 2) := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2)
      (by linarith : (3 / 2 : ℝ) ≤ d) (m + 1)
    have hm := mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ d)
    calc
      d * (3 / 2 : ℝ) ^ (m + 1) ≤ d * d ^ (m + 1) := hm
      _ = d ^ (m + 2) := by rw [pow_succ]; ring
  have hroot : (d * (3 / 2 : ℝ) ^ (m + 1)) ^ (1 / ν) ≤ d := by
    have hp := Real.rpow_le_rpow (by positivity : 0 ≤ d * (3 / 2 : ℝ) ^ (m + 1)) hbase ht0
    rw [← Real.rpow_natCast d (m + 2), ← Real.rpow_mul (by linarith : 0 ≤ d)] at hp
    exact hp.trans (by
      change d ^ (d * (1 / ν)) ≤ d
      convert Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ d) hdt using 1
      rw [Real.rpow_one])
  have hsecond : (2 * ((d / 2) * (3 / 2 : ℝ) ^ (m + 1)) ^ (1 / ν)) *
      (2 : ℝ) ^ (1 / ν) ≤ 2 * d := by
    rw [mul_assoc, ← Real.mul_rpow (by positivity) (by norm_num)]
    have he : d / 2 * (3 / 2 : ℝ) ^ (m + 1) * 2 = d * (3 / 2 : ℝ) ^ (m + 1) := by ring
    rw [he]
    exact mul_le_mul_of_nonneg_left hroot (by norm_num)
  -- Compare `2d ≤ 2ν` and cancel the positive multiplier.
  change max (d * ((2 : ℝ) ^ (m + 1)) ^ (1 / ν))
    (2 * ((d / 2) * (3 / 2 : ℝ) ^ (m + 1)) ^ (1 / ν)) ≤ _
  apply max_le
  · apply (mul_le_mul_iff_left₀ hq).mp
    exact hfirst.trans ((mul_le_mul_of_nonneg_left hdν (by norm_num)).trans hrhs)
  · apply (mul_le_mul_iff_left₀ hq).mp
    exact hsecond.trans ((mul_le_mul_of_nonneg_left hdν (by norm_num)).trans hrhs)

end GreensCDRP

end
