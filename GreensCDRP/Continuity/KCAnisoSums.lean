module

public import GreensCDRP.Continuity.KCAnisoLevels
public import GreensCDRP.Continuity.KCRoundBasic
import Mathlib.Tactic

/-!
# KC-16b: anisotropic link and edge sums

Interface of helper item KC-16b. Deterministic. `T = ∑ j, τ j`, `t = T ∑ j, τ j⁻¹`.
-/

public section

namespace GreensCDRP

private theorem step_bound {m : ℕ} {τ : Fin (m + 2) → ℝ}
    (hτ : ∀ i, 0 < τ i) (n : ℕ) (i : Fin (m + 2)) :
    (1 / 2 ^ kcAnisoLevel m τ n i : ℝ) ^ τ i ≤
      2 ^ (-((n : ℝ) * ∑ j, τ j)) := by
  have hl : (n : ℝ) * (∑ j, τ j) / τ i ≤ (kcAnisoLevel m τ n i : ℝ) := by
    rw [kcAnisoLevel_apply]
    exact Nat.le_ceil _
  have hexp : -((kcAnisoLevel m τ n i : ℝ) * τ i) ≤ -((n : ℝ) * ∑ j, τ j) := by
    have hh := (div_le_iff₀ (hτ i)).1 hl
    linarith
  calc
    (1 / 2 ^ kcAnisoLevel m τ n i : ℝ) ^ τ i =
        (2 : ℝ) ^ (-((kcAnisoLevel m τ n i : ℝ) * τ i)) := by
      rw [← neg_mul, Real.rpow_mul (by norm_num), Real.rpow_neg (by norm_num),
        Real.rpow_natCast, one_div]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

theorem kc_aniso_link_sum_le {m : ℕ} {τ : Fin (m + 2) → ℝ} (hτ : ∀ i, 0 < τ i) (n : ℕ) :
    ∑ k ∈ kcBox m (kcAnisoLevel m τ (n + 1)), ∑ i,
        |kcPt m (kcAnisoLevel m τ (n + 1)) k i -
          kcRound m (kcAnisoLevel m τ n) (kcPt m (kcAnisoLevel m τ (n + 1)) k) i| ^ τ i ≤
      4 ^ (m + 2) * 2 ^ (((n : ℝ) + 1) * ((∑ j, τ j) * ∑ j, (τ j)⁻¹)) *
        ((m + 2 : ℕ) : ℝ) * 2 ^ (-((n : ℝ) * ∑ j, τ j)) := by
  have hpoint (k : Fin (m + 2) → ℕ) (i : Fin (m + 2)) :
      |kcPt m (kcAnisoLevel m τ (n + 1)) k i -
        kcRound m (kcAnisoLevel m τ n) (kcPt m (kcAnisoLevel m τ (n + 1)) k) i| ^ τ i ≤
          2 ^ (-((n : ℝ) * ∑ j, τ j)) := by
    apply le_trans (Real.rpow_le_rpow (abs_nonneg _) ?_ (hτ i).le) (step_bound hτ n i)
    rw [abs_sub_comm]
    exact (abs_kcRound_sub_lt _ (fun j => by dsimp [kcPt]; positivity) i).le
  calc
    _ ≤ ∑ _k ∈ kcBox m (kcAnisoLevel m τ (n + 1)),
        ∑ _i : Fin (m + 2), (2 : ℝ) ^ (-((n : ℝ) * ∑ j, τ j)) := by
      apply Finset.sum_le_sum
      intro k _
      exact Finset.sum_le_sum fun i _ => hpoint k i
    _ = ((kcBox m (kcAnisoLevel m τ (n + 1))).card : ℝ) *
        ((m + 2 : ℕ) : ℝ) * 2 ^ (-((n : ℝ) * ∑ j, τ j)) := by simp; ring
    _ ≤ _ := by
      have hc := card_kcBox_kcAnisoLevel_le hτ (n + 1)
      simp only [Nat.cast_add, Nat.cast_one] at hc
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)

theorem kc_aniso_edge_le {m : ℕ} {τ : Fin (m + 2) → ℝ} (hτ : ∀ i, 0 < τ i) (n : ℕ)
    (i : Fin (m + 2)) :
    ((kcEdgeBox m (kcAnisoLevel m τ n) i).card : ℝ) * (1 / 2 ^ kcAnisoLevel m τ n i : ℝ) ^ τ i ≤
      4 ^ (m + 2) * 2 ^ ((n : ℝ) * ((∑ j, τ j) * ∑ j, (τ j)⁻¹)) *
        2 ^ (-((n : ℝ) * ∑ j, τ j)) := by
  have hcard : ((kcEdgeBox m (kcAnisoLevel m τ n) i).card : ℝ) ≤
      ((kcBox m (kcAnisoLevel m τ n)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card (show kcEdgeBox m (kcAnisoLevel m τ n) i ⊆
      kcBox m (kcAnisoLevel m τ n) from fun k hk => mem_kcBox.mpr (mem_kcEdgeBox.mp hk).2))
  exact mul_le_mul (hcard.trans (card_kcBox_kcAnisoLevel_le hτ n))
    (step_bound hτ n i) (by positivity) (by positivity)

end GreensCDRP

end
