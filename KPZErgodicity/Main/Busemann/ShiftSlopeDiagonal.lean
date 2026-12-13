module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Countable deterministic diagonal selection for the shift limit. -/

@[expose] public section

open Filter
open scoped Topology

namespace KPZErgodicity

/-- Shift common diagonal step 3, extending `shear_slope_common_diagonal` to countably
many pointwise controls. -/
theorem shift_slope_countable_diagonal (lam σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ lo p hi : ℕ → ℚ,
      (∀ j, lo j < p j ∧ p j < hi j ∧
        0 < σ * ((lo j : ℝ) - lam) ∧ 0 < σ * ((p j : ℝ) - lam) ∧
        0 < σ * ((hi j : ℝ) - lam)) ∧
      Tendsto (fun j => (lo j : ℝ)) atTop (nhds lam) ∧
      Tendsto (fun j => (p j : ℝ)) atTop (nhds lam) ∧
      Tendsto (fun j => (hi j : ℝ)) atTop (nhds lam) ∧
      ∀ (F : ℚ → ℚ → ℚ → ℕ → ℕ → ℝ) (B : ℚ → ℚ → ℚ → ℕ → ℝ)
        (A : ℕ → ℝ) (good : ℕ → ℕ → Prop),
        (∀ l q h, l < q → q < h → ∀ k,
          Tendsto (fun n => F l q h n k) atTop (nhds (B l q h k))) →
        (∀ k, Tendsto (fun j => B (lo j) (p j) (hi j) k) atTop (nhds (A k))) →
        (∀ j, ∀ᶠ n in atTop, good j n) →
        ∃ N : ℕ → ℕ, StrictMono N ∧
          (∀ j, j ≤ N j ∧ good j (N j)) ∧
          (∀ j k, k ≤ j → |F (lo j) (p j) (hi j) (N j) k -
            B (lo j) (p j) (hi j) k| < 1 / ((j : ℝ) + 1)) ∧
          ∀ k, Tendsto (fun j => F (lo j) (p j) (hi j) (N j) k)
            atTop (nhds (A k)) := by
  -- Pick a rational sequence on the strict side.
  have hs : ∃ p : ℕ → ℚ, (∀ j, 0 < σ * ((p j : ℝ) - lam)) ∧
      Tendsto (fun j => (p j : ℝ)) atTop (nhds lam) := by
    rcases hσ with rfl | rfl
    · obtain ⟨p, _, hp, ht⟩ := Real.exists_seq_rat_strictAnti_tendsto lam
      exact ⟨p, fun j => by simpa only [one_mul, sub_pos] using hp j, ht⟩
    · obtain ⟨p, _, hp, ht⟩ := Real.exists_seq_rat_strictMono_tendsto lam
      exact ⟨p, fun j => by simpa only [neg_one_mul, neg_sub, sub_pos] using hp j, ht⟩
  obtain ⟨p, hp, hpt⟩ := hs
  -- Density in the two disjoint intervals brackets each selected slope.
  have hb : ∀ j, ∃ l h : ℚ, l < p j ∧ p j < h ∧
      0 < σ * ((l : ℝ) - lam) ∧ 0 < σ * ((h : ℝ) - lam) ∧
      min lam (2 * (p j : ℝ) - lam) < (l : ℝ) ∧
      (h : ℝ) < max lam (2 * (p j : ℝ) - lam) := by
    intro j
    rcases hσ with rfl | rfl
    · have h : lam < (p j : ℝ) := by simpa only [one_mul, sub_pos] using hp j
      obtain ⟨l, hl, hlp⟩ := exists_rat_btwn h
      obtain ⟨u, hpu, hu⟩ := exists_rat_btwn (show (p j : ℝ) < 2 * (p j : ℝ) - lam by linarith)
      refine ⟨l, u, by exact_mod_cast hlp, by exact_mod_cast hpu, ?_, ?_, ?_, ?_⟩ <;>
        simp only [one_mul, sub_pos, min_eq_left (show lam ≤ 2 * (p j : ℝ) - lam by linarith),
          max_eq_right (show lam ≤ 2 * (p j : ℝ) - lam by linarith)] <;> linarith
    · have h : (p j : ℝ) < lam := by simpa only [neg_one_mul, neg_sub, sub_pos] using hp j
      obtain ⟨l, hl, hlp⟩ := exists_rat_btwn (show 2 * (p j : ℝ) - lam < (p j : ℝ) by linarith)
      obtain ⟨u, hpu, hu⟩ := exists_rat_btwn h
      refine ⟨l, u, by exact_mod_cast hlp, by exact_mod_cast hpu, ?_, ?_, ?_, ?_⟩ <;>
        simp only [neg_one_mul, neg_sub, sub_pos, min_eq_right (show 2 * (p j : ℝ) - lam ≤ lam by linarith),
          max_eq_left (show 2 * (p j : ℝ) - lam ≤ lam by linarith)] <;> linarith
  choose lo hi hb using hb
  -- Squeeze the brackets as their enclosing intervals shrink.
  have ht : Tendsto (fun j => 2 * (p j : ℝ) - lam) atTop (nhds lam) := by
    have ht := ((tendsto_const_nhds (x := (2 : ℝ))).mul hpt).sub
      (tendsto_const_nhds (x := lam))
    have heq : 2 * lam - lam = lam := by ring
    simpa only [heq] using ht
  have hmin : Tendsto (fun j => min lam (2 * (p j : ℝ) - lam)) atTop (nhds lam) := by
    simpa using (tendsto_const_nhds (x := lam)).min ht
  have hmax : Tendsto (fun j => max lam (2 * (p j : ℝ) - lam)) atTop (nhds lam) := by
    simpa using (tendsto_const_nhds (x := lam)).max ht
  have hlt : Tendsto (fun j => (lo j : ℝ)) atTop (nhds lam) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hmin hpt
      (fun j => (hb j).2.2.2.2.1.le) (fun j => (show (lo j : ℝ) < (p j : ℝ) by exact_mod_cast (hb j).1).le)
  have hut : Tendsto (fun j => (hi j : ℝ)) atTop (nhds lam) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hpt hmax
      (fun j => (show (p j : ℝ) < (hi j : ℝ) by exact_mod_cast (hb j).2.1).le) (fun j => (hb j).2.2.2.2.2.le)
  refine ⟨lo, p, hi, fun j => ⟨(hb j).1, (hb j).2.1, (hb j).2.2.1, hp j,
    (hb j).2.2.2.1⟩, hlt, hpt, hut, ?_⟩
  intro F B A good hF hB hgood
  -- Intersect finitely many pointwise error controls with the good event.
  have he : ∀ j, ∀ᶠ n in atTop, good j n ∧
      ∀ k ≤ j, |F (lo j) (p j) (hi j) n k - B (lo j) (p j) (hi j) k| <
        1 / ((j : ℝ) + 1) := by
    intro j
    have heps : 0 < 1 / ((j : ℝ) + 1) := by positivity
    have hc : ∀ᶠ n in atTop, ∀ k ∈ Finset.range (j + 1),
        |F (lo j) (p j) (hi j) n k - B (lo j) (p j) (hi j) k| <
          1 / ((j : ℝ) + 1) := by
      apply (eventually_all_finset _).2
      intro k hk
      simpa only [Real.dist_eq] using Metric.tendsto_nhds.1
        (hF (lo j) (p j) (hi j) (hb j).1 (hb j).2.1 k) _ heps
    filter_upwards [hgood j, hc] with n hn hc
    exact ⟨hn, fun k hk => hc k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))⟩
  choose t ht using fun j => eventually_atTop.1 (he j)
  let N : ℕ → ℕ := fun j => Nat.rec (max 0 (t 0))
    (fun i v => max (max (i + 1) (t (i + 1))) (v + 1)) j
  have hbound : ∀ j, j ≤ N j ∧ t j ≤ N j := by
    intro j
    cases j with
    | zero => exact ⟨Nat.zero_le _, le_max_right _ _⟩
    | succ j => exact ⟨le_trans (le_max_left _ _) (le_max_left _ _),
        le_trans (le_max_right _ _) (le_max_left _ _)⟩
  have hmono : StrictMono N := by
    apply strictMono_nat_of_lt_succ
    intro j
    exact lt_of_lt_of_le (Nat.lt_succ_self (N j)) (le_max_right _ _)
  have hN j := ht j (N j) (hbound j).2
  refine ⟨N, hmono, fun j => ⟨(hbound j).1, (hN j).1⟩,
    fun j k hk => (hN j).2 k hk, ?_⟩
  -- The diagonal error tends to zero, so the moving profile has the same limit.
  intro k
  have hd : Tendsto (fun j => |F (lo j) (p j) (hi j) (N j) k -
      B (lo j) (p j) (hi j) k|) atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
    · exact Filter.Eventually.of_forall (fun _ => abs_nonneg _)
    · filter_upwards [eventually_ge_atTop k] with j hj
      exact ((hN j).2 k hj).le
  have hsub : Tendsto (fun j => F (lo j) (p j) (hi j) (N j) k -
      B (lo j) (p j) (hi j) k) atTop (nhds 0) := by
    apply tendsto_iff_dist_tendsto_zero.2
    simpa only [Real.dist_eq, sub_zero] using hd
  simpa only [zero_add, sub_add_cancel] using hsub.add (hB k)

end KPZErgodicity
