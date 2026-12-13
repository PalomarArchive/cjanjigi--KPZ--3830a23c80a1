module

public import GreensCDRP.Continuity.KCDefs
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic

public section

namespace GreensCDRP

private theorem parity_sum (N : ℕ) :
    ∑ j ∈ Finset.range (2 * N + 1), ((j % 2 : ℕ) : ℝ) = N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h : 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 := by omega
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h1 : (2 * N + 1) % 2 = 1 := by omega
    have h2 : (2 * N + 1 + 1) % 2 = 0 := by omega
    simp [h1, h2]

private theorem round_parity (m n : ℕ) (k : Fin (m + 2) → ℕ) (i : Fin (m + 2)) :
    |kcPt m (fun _ => n + 1) k i -
      kcRound m (fun _ => n) (kcPt m (fun _ => n + 1) k) i| =
      ((k i % 2 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) := by
  have hp : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hs : (k i : ℝ) / (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n = (k i : ℝ) / 2 := by
    rw [pow_succ]
    field_simp
  have hfloor : ⌊(k i : ℝ) / 2⌋₊ = k i / 2 := Nat.floor_div_eq_div (k i) 2
  have hdecomp : k i = 2 * (k i / 2) + k i % 2 := by omega
  have hcast : (k i : ℝ) = 2 * (k i / 2 : ℕ) + (k i % 2 : ℕ) := by exact_mod_cast hdecomp
  rcases Nat.mod_two_eq_zero_or_one (k i) with he | ho
  · have hc : (k i : ℝ) / 2 = (k i / 2 : ℕ) := by rw [he] at hcast; push_cast at hcast; linarith
    simp only [kcRound, kcPt, kcRoundIdx, hs]
    split_ifs <;> rw [hc] <;> simp only [Nat.ceil_natCast, Nat.floor_natCast]
    all_goals
      rw [he]
      push_cast
      have hz : (k i : ℝ) / 2 ^ (n + 1) - (k i / 2 : ℕ) / 2 ^ n = 0 := by
        rw [hcast, he, Nat.cast_zero, add_zero, pow_succ]; field_simp; ring
      rw [hz, abs_zero, zero_div]
  · have hc : ⌈(k i : ℝ) / 2⌉₊ = k i / 2 + 1 := by
      apply (Nat.ceil_eq_iff (by omega)).mpr
      rw [ho] at hcast
      push_cast at hcast
      constructor <;> push_cast <;> linarith
    simp only [kcRound, kcPt, kcRoundIdx, hs]
    split_ifs
    · rw [hc, ho]
      push_cast
      have hz : (k i : ℝ) / 2 ^ (n + 1) - ((k i / 2 : ℕ) + 1) / 2 ^ n = -(1 / 2 ^ (n + 1)) := by
        rw [ho] at hcast
        push_cast at hcast
        rw [hcast, pow_succ]; field_simp; ring
      rw [hz, abs_neg, abs_of_nonneg (by positivity)]
    · rw [hfloor, ho]
      push_cast
      have hz : (k i : ℝ) / 2 ^ (n + 1) - (k i / 2 : ℕ) / 2 ^ n = 1 / 2 ^ (n + 1) := by
        rw [ho] at hcast
        push_cast at hcast
        rw [hcast, pow_succ]; field_simp; ring
      rw [hz, abs_of_nonneg (by positivity)]

theorem kc_iso_link_sum_le (m n : ℕ) {α : ℝ} (hα : 0 < α) :
    ∑ k ∈ kcBox m (fun _ => n + 1), ∑ i,
        |kcPt m (fun _ => n + 1) k i - kcRound m (fun _ => n) (kcPt m (fun _ => n + 1) k) i| ^
          (((m + 2 : ℕ) : ℝ) + α) ≤
      (((m + 2 : ℕ) : ℝ) / 2) * (3 / 2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-(((n : ℝ) + 1) * α)) := by
  classical
  have ht : (((m + 2 : ℕ) : ℝ) + α) ≠ 0 := by positivity
  have hpar (j : ℕ) : ((j % 2 : ℕ) : ℝ) ^ (((m + 2 : ℕ) : ℝ) + α) = ((j % 2 : ℕ) : ℝ) := by
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · rw [h, Nat.cast_zero]
      exact Real.zero_rpow ht
    · rw [h, Nat.cast_one]
      exact Real.one_rpow _
  have hp : 0 < (2 : ℝ) ^ (n + 1) := by positivity
  have hpow : ((2 : ℝ) ^ (n + 1)) ^ (((m + 2 : ℕ) : ℝ) + α) =
      ((2 : ℝ) ^ (n + 1)) ^ (m + 2) * (2 : ℝ) ^ (((n : ℝ) + 1) * α) := by
    rw [Real.rpow_add hp, Real.rpow_natCast, ← Real.rpow_natCast_mul (by norm_num)]
    simp
  have hcount (i : Fin (m + 2)) :
      ∑ k ∈ kcBox m (fun _ => n + 1), ((k i % 2 : ℕ) : ℝ) =
        ((2 : ℝ) ^ (n + 1) + 1) ^ (m + 1) * (2 : ℝ) ^ n := by
    rw [kcBox, Fintype.sum_piFinset_apply (fun j : ℕ => ((j % 2 : ℕ) : ℝ)) (Finset.range _) i]
    have hN : (2 : ℕ) ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; omega
    rw [hN, parity_sum]
    simp [nsmul_eq_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hsum :
      (∑ k ∈ kcBox m (fun _ => n + 1), ∑ i,
        |kcPt m (fun _ => n + 1) k i - kcRound m (fun _ => n) (kcPt m (fun _ => n + 1) k) i| ^
          (((m + 2 : ℕ) : ℝ) + α)) =
        (m + 2 : ℕ) * (((2 : ℝ) ^ (n + 1) + 1) ^ (m + 1) * 2 ^ n) /
          (((2 : ℝ) ^ (n + 1)) ^ (((m + 2 : ℕ) : ℝ) + α)) := by
    have hterm (k : Fin (m + 2) → ℕ) (i : Fin (m + 2)) :
        |kcPt m (fun _ => n + 1) k i -
          kcRound m (fun _ => n) (kcPt m (fun _ => n + 1) k) i| ^
            (((m + 2 : ℕ) : ℝ) + α) =
          ((k i % 2 : ℕ) : ℝ) / ((2 : ℝ) ^ (n + 1)) ^ (((m + 2 : ℕ) : ℝ) + α) := by
      rw [round_parity, Real.div_rpow (Nat.cast_nonneg (k i % 2)) hp.le, hpar]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_div, hcount]
    simp [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
  have halg :
      (m + 2 : ℕ) * (((2 : ℝ) ^ (n + 1) + 1) ^ (m + 1) * 2 ^ n) /
          (((2 : ℝ) ^ (n + 1)) ^ (((m + 2 : ℕ) : ℝ) + α)) =
      (((m + 2 : ℕ) : ℝ) / 2) * (1 + 1 / (2 : ℝ) ^ (n + 1)) ^ (m + 1) *
        (2 : ℝ) ^ (-(((n : ℝ) + 1) * α)) := by
    rw [hpow, Real.rpow_neg (by norm_num)]
    have hb : 1 + 1 / (2 : ℝ) ^ (n + 1) = ((2 : ℝ) ^ (n + 1) + 1) / (2 : ℝ) ^ (n + 1) := by
      field_simp
    rw [hb, div_pow, show m + 2 = (m + 1) + 1 by omega, pow_succ]
    rw [pow_succ (2 : ℝ) n]
    field_simp
    ring
  have hone : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
    rw [pow_succ]
    have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    nlinarith
  have hbase : 1 + 1 / (2 : ℝ) ^ (n + 1) ≤ (3 / 2 : ℝ) := by
    have hh := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hone
    linarith
  rw [hsum, halg]
  gcongr

end GreensCDRP

end
