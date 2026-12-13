module

public import GreensCDRP.Continuity.KCDefs
import Mathlib.Tactic

/-!
# Isotropic grid edge count

The grid moment step of `thm:KC` uses the enclosing box count
`2^n (2^n + 1)^(m+1)`. Combining it with the single-edge power gives geometric decay
(`kolm-c-9`); restricting to the ordered domain can only reduce the sum.
-/

@[expose] public section

namespace GreensCDRP

/-- Combine the full-box edge count with the isotropic increment power to obtain decay
`2^(-n * α)` (`thm:KC`, corrected grid count for `kolm-c-9`). -/
theorem kc_iso_edge_le (m n : ℕ) (i : Fin (m + 2)) {α : ℝ} :
    ((kcEdgeBox m (fun _ => n) i).card : ℝ) * (1 / 2 ^ n : ℝ) ^ (((m + 2 : ℕ) : ℝ) + α) ≤
      2 ^ (m + 1) * (2 : ℝ) ^ (-((n : ℝ) * α)) := by
  classical
  -- There are `2^n` choices along the edge and `2^n + 1` in each other coordinate.
  have hc : (kcEdgeBox m (fun _ => n) i).card =
      2 ^ n * (2 ^ n + 1) ^ (m + 1) := by
    rw [card_kcEdgeBox, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [ite_true]
    congr 1
    calc
      _ = ∏ _j ∈ Finset.univ.erase i, (2 ^ n + 1) := by
        apply Finset.prod_congr rfl
        intro j hj
        simp only [Finset.mem_erase] at hj
        exact ite_eq_right hj.1
      _ = _ := by simp
  -- Bound each extra endpoint factor by twice the grid size, then cancel dimension powers.
  have hp : 0 < (2 : ℝ) ^ n := by positivity
  have hq : 0 < (1 / 2 ^ n : ℝ) := by positivity
  have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hb : (2 : ℝ) ^ n + 1 ≤ 2 * 2 ^ n := by linarith
  have he : (1 / 2 ^ n : ℝ) ^ α = (2 : ℝ) ^ (-((n : ℝ) * α)) := by
    rw [one_div, ← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have hs : (2 : ℝ) ^ n * (2 * 2 ^ n) ^ (m + 1) *
      (1 / 2 ^ n : ℝ) ^ (m + 2) = 2 ^ (m + 1) := by
    rw [mul_pow, one_div_pow, show m + 2 = (m + 1) + 1 by omega, pow_succ]
    field_simp
    rw [pow_succ]
    ring
  have hcr : ((kcEdgeBox m (fun _ => n) i).card : ℝ) =
      (2 : ℝ) ^ n * (2 ^ n + 1) ^ (m + 1) := by
    exact_mod_cast hc
  rw [hcr, Real.rpow_add hq, Real.rpow_natCast, he]
  calc
    _ ≤ ((2 : ℝ) ^ n * (2 * 2 ^ n) ^ (m + 1)) *
        ((1 / 2 ^ n : ℝ) ^ (m + 2) * (2 : ℝ) ^ (-((n : ℝ) * α))) := by
      apply mul_le_mul_of_nonneg_right
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb _) (le_of_lt hp)
      · positivity
    _ = _ := by rw [← mul_assoc, hs]

end GreensCDRP

end
