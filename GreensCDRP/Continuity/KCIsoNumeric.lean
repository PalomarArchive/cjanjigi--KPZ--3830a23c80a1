module

public import GreensCDRP.Continuity.KCIsoNumericBasic
public import GreensCDRP.Continuity.KCIsoStarSmall
public import GreensCDRP.Continuity.KCIsoStarLarge

import Mathlib.Tactic

/-!
# Comparison with the explicit isotropic constant

The geometric parent-chain sum for `thm:KC(a)` is bounded by the constant in `kolm-c-4`.
Separate estimates according to the size of `x^ν` control the rooted chain coefficient;
the coordinate sum supplies a lower bound before raising back to the moment power.
-/

@[expose] public section

namespace GreensCDRP

/-- Compare the summed parent-chain coefficient with the explicit isotropic constant
(`thm:KC(a)`, `kolm-c-4`). -/
theorem kc_iso_numeric {m : ℕ} {α ν : ℝ} (hα : 0 < α) (hν : ((m + 2 : ℕ) : ℝ) + α ≤ ν)
    {σ : Fin (m + 2) → ℝ} (hσ : ∀ i, σ i ∈ Set.Ioo 0 (α / ν)) {σs : ℝ}
    (hσs : ∃ i, σ i = σs) (hσle : ∀ i, σ i ≤ σs) :
    (((m + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ (m + 1)) ^ (1 / ν) +
        2 * ((((m + 2 : ℕ) : ℝ) / 2) * (3 / 2 : ℝ) ^ (m + 1)) ^ (1 / ν) *
          ((2 : ℝ) ^ (-(α / ν)) / (1 - (2 : ℝ) ^ (-(α / ν))))) ^ ν *
        (2 : ℝ) ^ (σs * ν) / (1 - ((2 : ℝ) ^ (σs - α / ν)) ^ ν) ≤
      (∑ i, (2 : ℝ) ^ (σ i + 1) /
        ((1 - (2 : ℝ) ^ (σ i - α / ν)) * (1 - (2 : ℝ) ^ (-(α / ν))))) ^ ν := by
  have hd : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by norm_num
  have hv : 0 < ν := by linarith
  have hs : σs ∈ Set.Ioo 0 (α / ν) := by
    constructor
    · exact lt_of_lt_of_le (hσ 0).1 (hσle 0)
    · obtain ⟨i, hi⟩ := hσs
      rw [← hi]
      exact (hσ i).2
  let a : ℝ := ((m + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ (m + 1)) ^ (1 / ν)
  let b : ℝ := 2 * ((((m + 2 : ℕ) : ℝ) / 2) * (3 / 2 : ℝ) ^ (m + 1)) ^ (1 / ν)
  let x : ℝ := (2 : ℝ) ^ (σs - α / ν)
  let y : ℝ := (2 : ℝ) ^ (-(α / ν))
  let z : ℝ := (2 : ℝ) ^ σs
  let D : ℝ := 1 - x ^ ν
  let R : ℝ := (2 : ℝ) ^ (σs + 1) / (1 - x) +
    2 * (((m + 2 : ℕ) : ℝ) - 1) / (1 - y)
  let P : ℝ := ∑ i, (2 : ℝ) ^ (σ i + 1) /
    ((1 - (2 : ℝ) ^ (σ i - α / ν)) * (1 - y))
  have hx0 : 0 < x := Real.rpow_pos_of_pos (by norm_num) _
  have hx1 : x < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hs.2)
  have hy0 : 0 < y := Real.rpow_pos_of_pos (by norm_num) _
  have hy1 : y < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr (div_pos hα hv))
  have he : 0 < 1 - y := sub_pos.mpr hy1
  have hD : 0 < D := sub_pos.mpr (Real.rpow_lt_one hx0.le hx1 hv)
  -- Estimate the rooted coefficient in the two geometric-ratio regimes.
  have hstar : z * max a b / D ^ (1 / ν) ≤ R := by
    rcases le_or_gt (x ^ ν) (1 / 2) with hsmall | hlarge
    · exact kc_iso_star_small hα hν hs hsmall
    · exact kc_iso_star_large hα hν hs hlarge
  have hB : a + b * (y / (1 - y)) ≤ max a b / (1 - y) :=
    kc_iso_Bprime_le hy0.le hy1
  have hP : R / (1 - y) ≤ P := kc_iso_P_lower hα hv hσ hσs
  -- The maximal-order term and the other coordinate terms together bound the root.
  have hroot : (a + b * (y / (1 - y))) * z / D ^ (1 / ν) ≤ P := by
    calc
      _ ≤ (max a b / (1 - y)) * z / D ^ (1 / ν) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hB (by dsimp [z]; positivity)) (by positivity)
      _ = (z * max a b / D ^ (1 / ν)) / (1 - y) := by ring
      _ ≤ R / (1 - y) := div_le_div_of_nonneg_right hstar he.le
      _ ≤ P := hP
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hbase : 0 ≤ a + b * (y / (1 - y)) :=
    add_nonneg ha (mul_nonneg hb (div_nonneg hy0.le he.le))
  have hz : 0 ≤ z := by dsimp [z]; positivity
  -- Raise the root inequality to `ν` and cancel the positive geometric denominator.
  have H := Real.rpow_le_rpow (div_nonneg (mul_nonneg hbase hz) (by positivity)) hroot hv.le
  rw [Real.div_rpow (mul_nonneg hbase hz) (by positivity),
    Real.mul_rpow hbase hz, ← Real.rpow_mul hD.le,
    one_div_mul_cancel hv.ne', Real.rpow_one] at H
  have hzpow : z ^ ν = (2 : ℝ) ^ (σs * ν) := by
    dsimp [z]
    rw [← Real.rpow_mul (by norm_num)]
  rw [hzpow] at H
  exact H


end GreensCDRP

end
