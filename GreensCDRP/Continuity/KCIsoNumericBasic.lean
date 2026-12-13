module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

/-!
# Elementary inequalities for the isotropic Kolmogorov–Chentsov constant

Lower bounds, convex combinations and Bernoulli's inequality for `kolm-c-4`.
-/

@[expose] public section

namespace GreensCDRP

/-- A lower bound for the isotropic specialization of the constant in `kolm-c-4`. -/
theorem kc_iso_P_lower {m : ℕ} {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) {σ : Fin (m + 2) → ℝ}
    (hσ : ∀ i, σ i ∈ Set.Ioo 0 (α / ν)) {σs : ℝ} (hσs : ∃ i, σ i = σs) :
    (2 ^ (σs + 1) / (1 - (2 : ℝ) ^ (σs - α / ν)) +
        2 * ((m + 2 : ℕ) - 1 : ℝ) / (1 - (2 : ℝ) ^ (-(α / ν)))) / (1 - (2 : ℝ) ^ (-(α / ν))) ≤
      ∑ i, (2 : ℝ) ^ (σ i + 1) / ((1 - (2 : ℝ) ^ (σ i - α / ν)) * (1 - (2 : ℝ) ^ (-(α / ν)))) :=
  by
  classical
  obtain ⟨j, hj⟩ := hσs
  have hq : 0 < α / ν := div_pos hα hν
  have hd : 0 < 1 - (2 : ℝ) ^ (-(α / ν)) := by
    have := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (neg_neg_of_pos hq)
    linarith
  have ht (i : Fin (m + 2)) :
      2 / (1 - (2 : ℝ) ^ (-(α / ν))) ≤
        (2 : ℝ) ^ (σ i + 1) / (1 - (2 : ℝ) ^ (σ i - α / ν)) := by
    have hp := (hσ i).1
    have hn := (hσ i).2
    have he : 0 < 1 - (2 : ℝ) ^ (σ i - α / ν) := by
      have := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (sub_neg.mpr hn)
      linarith
    have hb : 2 ≤ (2 : ℝ) ^ (σ i + 1) := by
      convert Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : 1 ≤ σ i + 1) using 1; norm_num
    have hc : 1 - (2 : ℝ) ^ (σ i - α / ν) ≤ 1 - (2 : ℝ) ^ (-(α / ν)) := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : -(α / ν) ≤ σ i - α / ν)
      linarith
    exact (div_le_div_of_nonneg_left (by norm_num) he hc).trans (div_le_div_of_nonneg_right hb he.le)
  have hs := Finset.sum_le_sum (s := Finset.univ.erase j) (fun i _ => ht i)
  have hcard : ((Finset.univ.erase j).card : ℝ) = ((m + 2 : ℕ) - 1 : ℝ) := by
    simp
    ring
  rw [Finset.sum_const, nsmul_eq_mul, hcard] at hs
  have hs' := add_le_add_right hs ((2 : ℝ) ^ (σ j + 1) / (1 - (2 : ℝ) ^ (σ j - α / ν)))
  rw [Finset.add_sum_erase Finset.univ (fun i => (2 : ℝ) ^ (σ i + 1) / (1 - (2 : ℝ) ^ (σ i - α / ν))) (Finset.mem_univ j)] at hs'
  have hf := div_le_div_of_nonneg_right hs' hd.le
  rw [Finset.sum_div] at hf
  simp only [div_div] at hf
  rw [hj] at hf
  convert hf using 1; ring

/-- Bound the convex combination used to compare the constants in `kolm-c-4`. -/
theorem kc_iso_Bprime_le {a b y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    a + b * (y / (1 - y)) ≤ max a b / (1 - y) := by
  have hd : 0 < 1 - y := sub_pos.mpr hy1
  apply (le_div_iff₀ hd).mpr
  have ha := mul_le_mul_of_nonneg_left (le_max_left a b) hd.le
  have hb := mul_le_mul_of_nonneg_left (le_max_right a b) hy0
  field_simp
  nlinarith

/-- Bernoulli's inequality in the geometric-factor comparison for `kolm-c-4`. -/
theorem one_sub_rpow_ge {x ν : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hν : 1 ≤ ν) :
    ν * x ^ ν * (1 - x) ≤ 1 - x ^ ν := by
  have hb := one_add_mul_self_le_rpow_one_add (s := 1 / x - 1) (by have := one_div_pos.mpr hx0; linarith) hν
  have hm := mul_le_mul_of_nonneg_left hb (Real.rpow_pos_of_pos hx0 ν).le
  have he : x ^ ν * (1 + (1 / x - 1)) ^ ν = 1 := by
    have hinv : 1 + (1 / x - 1) = 1 / x := by ring
    rw [← Real.mul_rpow hx0.le (by rw [hinv]; exact (one_div_pos.mpr hx0).le)]
    have : x * (1 + (1 / x - 1)) = 1 := by rw [hinv]; field_simp
    rw [this, Real.one_rpow]
  rw [he] at hm
  have hc : x ^ ν ≤ x ^ (ν - 1) := Real.rpow_le_rpow_of_exponent_ge hx0 hx1.le (by linarith)
  have hr : x ^ (ν - 1) = x ^ ν / x := by
    rw [Real.rpow_sub hx0, Real.rpow_one]
  rw [hr] at hc
  have hν0 : 0 ≤ ν := by linarith
  have hk := mul_le_mul_of_nonneg_left hc (mul_nonneg hν0 (sub_nonneg.mpr hx1.le))
  have hstrong : x ^ ν + ν * (1 - x) * (x ^ ν / x) ≤ 1 := by
    calc
      x ^ ν + ν * (1 - x) * (x ^ ν / x) = x ^ ν * (1 + ν * (1 / x - 1)) := by
        field_simp
      _ ≤ 1 := hm
  nlinarith only [hstrong, hk]

end GreensCDRP

end
