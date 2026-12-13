module

public import GreensCDRP.Continuity.KCDefs
import Mathlib.Tactic

/-!
# KC-16a: the anisotropic level schedule and its grid count

Interface of helper item KC-16a. `T = ∑ j, τ j`, `t = T ∑ j, τ j⁻¹`.
-/

public section

namespace GreensCDRP

theorem kcAnisoLevel_zero (m : ℕ) (τ : Fin (m + 2) → ℝ) (i : Fin (m + 2)) :
    kcAnisoLevel m τ 0 i = 0 := by
  simp only [kcAnisoLevel_apply, Nat.cast_zero, zero_mul, zero_div, Nat.ceil_zero]

theorem kcAnisoLevel_mono {m : ℕ} {τ : Fin (m + 2) → ℝ} (hτ : ∀ i, 0 < τ i) (n : ℕ)
    (i : Fin (m + 2)) : kcAnisoLevel m τ n i ≤ kcAnisoLevel m τ (n + 1) i := by
  rw [kcAnisoLevel_apply, kcAnisoLevel_apply]
  apply Nat.ceil_mono
  have hT : 0 ≤ ∑ j, τ j := Finset.sum_nonneg fun j _ => (hτ j).le
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hT) (hτ i).le

theorem le_kcAnisoLevel {m : ℕ} {τ : Fin (m + 2) → ℝ} (hτ : ∀ i, 0 < τ i) (n : ℕ)
    (i : Fin (m + 2)) : n ≤ kcAnisoLevel m τ n i := by
  have hT : τ i ≤ ∑ j, τ j := Finset.single_le_sum (fun j _ => (hτ j).le) (Finset.mem_univ i)
  have hn : (n : ℝ) ≤ (n : ℝ) * (∑ j, τ j) / τ i := by
    apply (le_div_iff₀ (hτ i)).2
    exact mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg n)
  rw [kcAnisoLevel_apply]
  exact_mod_cast hn.trans (Nat.le_ceil _)

theorem kcAnisoLevel_lt {m : ℕ} {τ : Fin (m + 2) → ℝ} (hτ : ∀ i, 0 < τ i) (n : ℕ)
    (i : Fin (m + 2)) : (kcAnisoLevel m τ n i : ℝ) < n * (∑ j, τ j) / τ i + 1 := by
  rw [kcAnisoLevel_apply]
  exact Nat.ceil_lt_add_one (div_nonneg
    (mul_nonneg (Nat.cast_nonneg n) (Finset.sum_nonneg fun j _ => (hτ j).le)) (hτ i).le)

/-- The grid count, uniform in `δ`: `#box ≤ 4^d 2^{n t}`. -/
theorem card_kcBox_kcAnisoLevel_le {m : ℕ} {τ : Fin (m + 2) → ℝ} (hτ : ∀ i, 0 < τ i)
    (n : ℕ) :
    ((kcBox m (kcAnisoLevel m τ n)).card : ℝ) ≤
      4 ^ (m + 2) * 2 ^ ((n : ℝ) * ((∑ j, τ j) * ∑ j, (τ j)⁻¹)) := by
  have hcoord (i : Fin (m + 2)) :
      (2 : ℝ) ^ kcAnisoLevel m τ n i + 1 ≤ 4 * (2 : ℝ) ^ ((n : ℝ) * (∑ j, τ j) / τ i) := by
    have hpow : (2 : ℝ) ^ kcAnisoLevel m τ n i ≤
        (2 : ℝ) ^ ((n : ℝ) * (∑ j, τ j) / τ i + 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (kcAnisoLevel_lt hτ n i).le
    have hone : 1 ≤ (2 : ℝ) ^ kcAnisoLevel m τ n i := one_le_pow₀ (by norm_num)
    rw [Real.rpow_add (by norm_num), Real.rpow_one] at hpow
    nlinarith
  rw [card_kcBox, Nat.cast_prod]
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  calc
    (∏ i, ((2 : ℝ) ^ kcAnisoLevel m τ n i + 1)) ≤
        ∏ i, (4 * (2 : ℝ) ^ ((n : ℝ) * (∑ j, τ j) / τ i)) :=
      Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => hcoord i)
    _ = 4 ^ (m + 2) * 2 ^ ((n : ℝ) * ((∑ j, τ j) * ∑ j, (τ j)⁻¹)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 2
      simp only [div_eq_mul_inv, ← Finset.mul_sum]
      ring

theorem kc_aniso_sum_inv_lt_one {m : ℕ} {α : Fin (m + 2) → ℝ} (hα : ∀ i, 0 < α i) :
    ∑ j, (((m + 2 : ℕ) : ℝ) + α j)⁻¹ < 1 := by
  have hd : (0 : ℝ) < (m + 2 : ℕ) := by positivity
  have hs : (∑ j, (((m + 2 : ℕ) : ℝ) + α j)⁻¹) <
      ∑ _j : Fin (m + 2), ((m + 2 : ℕ) : ℝ)⁻¹ := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro j _
    exact (inv_lt_inv₀ (by linarith [hα j]) hd).2 (by linarith [hα j])
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_inv_cancel₀ hd.ne'] using hs

/-- A constant admissible order for the assembly. -/
theorem kc_aniso_exists_admissible {m : ℕ} {α : Fin (m + 2) → ℝ} (hα : ∀ i, 0 < α i) {ν : ℝ}
    (hν : 0 < ν) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ i,
      c₀ < (((m + 2 : ℕ) : ℝ) + α i) * (1 - ∑ j, (((m + 2 : ℕ) : ℝ) + α j)⁻¹) / ν := by
  let g : ℝ := 1 - ∑ j, (((m + 2 : ℕ) : ℝ) + α j)⁻¹
  have hg : 0 < g := sub_pos.mpr (kc_aniso_sum_inv_lt_one hα)
  have hd : (0 : ℝ) < (m + 2 : ℕ) := by positivity
  refine ⟨((m + 2 : ℕ) : ℝ) * g / (2 * ν), div_pos (mul_pos hd hg) (mul_pos (by norm_num) hν), ?_⟩
  intro i
  change ((m + 2 : ℕ) : ℝ) * g / (2 * ν) < (((m + 2 : ℕ) : ℝ) + α i) * g / ν
  apply (div_lt_div_iff₀ (mul_pos (by norm_num) hν) hν).2
  have hi := mul_pos (hα i) hg
  nlinarith [mul_pos hd hg]

end GreensCDRP

end
