module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib

/-!
# Weighted capped series

Helper item Q01 of the Run 028 ICM/CICM blueprint (revision 2, module A). Facts about the series
`∑' j, 2 ^ (-(j + 1)) * min 1 (t j)` that make up the ICM and CICM distances, and two
ε-approximation criteria for real sequences.
-/

@[expose] public section

namespace GreensCDRP

open Filter Topology

/-- `eq:ICMm`, `eq:CICMm`: the weights are positive. -/
theorem two_zpow_neg_succ_pos (j : ℕ) : 0 < (2 : ℝ) ^ (-(j + 1 : ℤ)) := by
  exact zpow_pos (by norm_num) _

/-- `eq:ICMm`, `eq:CICMm`: the weights are summable. -/
theorem summable_two_zpow_neg_succ : Summable fun j : ℕ => (2 : ℝ) ^ (-(j + 1 : ℤ)) := by
  convert summable_geometric_two.mul_right (1 / 2 : ℝ) using 1
  ext j
  simp only [zpow_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_one, mul_inv_rev, one_div, inv_pow]
  ring

/-- `eq:ICMm`, `eq:CICMm`: a weighted series with coefficients in `[0,1]` is summable. -/
theorem summable_two_zpow_neg_succ_mul {t : ℕ → ℝ} (h0 : ∀ j, 0 ≤ t j) (h1 : ∀ j, t j ≤ 1) :
    Summable fun j : ℕ => (2 : ℝ) ^ (-(j + 1 : ℤ)) * t j := by
  exact Summable.of_nonneg_of_le (fun j => mul_nonneg (two_zpow_neg_succ_pos j).le (h0 j))
    (fun j => by simpa only [mul_one] using mul_le_mul_of_nonneg_left (h1 j) (two_zpow_neg_succ_pos j).le) summable_two_zpow_neg_succ

/-- `eq:ICMm`, `eq:CICMm`: `min 1` is subadditive on nonnegative reals. -/
theorem min_one_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min 1 (a + b) ≤ min 1 a + min 1 b := by
  rcases le_total 1 a with ha1 | ha1 <;> rcases le_total 1 b with hb1 | hb1
  all_goals simp only [min_eq_left ha1, min_eq_left hb1, min_eq_right ha1, min_eq_right hb1]
  all_goals have := min_le_left (1 : ℝ) (a+b)
  all_goals have := min_le_right (1 : ℝ) (a+b)
  all_goals linarith

/-- `eq:ICMm`, `eq:CICMm`: the triangle inequality for the capped distance on `ℝ`. -/
theorem min_one_abs_sub_le (x y z : ℝ) :
    min 1 |x - z| ≤ min 1 |x - y| + min 1 |y - z| := by
  exact (min_le_min_left 1 (abs_sub_le x y z)).trans (min_one_add_le (abs_nonneg _) (abs_nonneg _))

/-- `eq:ICMm`, `eq:CICMm`: a coordinatewise triangle bound passes to the weighted capped series. -/
theorem tsum_two_zpow_mul_min_one_triangle {a b c : ℕ → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (hc : ∀ j, 0 ≤ c j)
    (ht : ∀ j, a j ≤ b j + c j) :
    (∑' j : ℕ, (2 : ℝ) ^ (-(j + 1 : ℤ)) * min 1 (a j)) ≤
      (∑' j : ℕ, (2 : ℝ) ^ (-(j + 1 : ℤ)) * min 1 (b j)) +
      ∑' j : ℕ, (2 : ℝ) ^ (-(j + 1 : ℤ)) * min 1 (c j) := by
  -- The cap bounds each coefficient by one, so all three series converge.
  have hs (t : ℕ → ℝ) (h : ∀ j, 0 ≤ t j) :=
    summable_two_zpow_neg_succ_mul (fun j => le_min zero_le_one (h j))
      (fun j => min_le_left 1 (t j))
  -- Apply the capped triangle bound termwise and then sum.
  rw [← (hs b hb).tsum_add (hs c hc)]
  exact (hs a ha).tsum_le_tsum (fun j => by
    have hm := (min_le_min_left 1 (ht j)).trans (min_one_add_le (hb j) (hc j))
    simpa only [mul_add] using mul_le_mul_of_nonneg_left hm (two_zpow_neg_succ_pos j).le)
    ((hs b hb).add (hs c hc))

/-- `eq:ICMm`, `eq:CICMm`: a weighted capped series of nonnegative terms is nonnegative. -/
theorem tsum_two_zpow_mul_min_one_nonneg {t : ℕ → ℝ} (h0 : ∀ j, 0 ≤ t j) :
    0 ≤ ∑' j : ℕ, (2 : ℝ) ^ (-(j + 1 : ℤ)) * min 1 (t j) := by
  exact tsum_nonneg (fun j => mul_nonneg (two_zpow_neg_succ_pos j).le (le_min zero_le_one (h0 j)))

/-- `eq:ICMm`, `eq:CICMm`: each term of a weighted capped series is bounded by the series. -/
theorem term_le_tsum_two_zpow_mul_min_one {t : ℕ → ℝ} (h0 : ∀ j, 0 ≤ t j) (j : ℕ) :
    (2 : ℝ) ^ (-(j + 1 : ℤ)) * min 1 (t j) ≤
      ∑' i : ℕ, (2 : ℝ) ^ (-(i + 1 : ℤ)) * min 1 (t i) := by
  exact (summable_two_zpow_neg_succ_mul (fun i => le_min zero_le_one (h0 i)) (fun i => min_le_left _ _)).le_tsum j (fun i _ => mul_nonneg (two_zpow_neg_succ_pos i).le (le_min zero_le_one (h0 i)))

/-- `eq:ICMm`, `eq:CICMm`: termwise convergence to `0` gives convergence of the weighted capped series to `0`. -/
theorem tendsto_tsum_two_zpow_mul_min_one {t : ℕ → ℕ → ℝ} (h0 : ∀ n j, 0 ≤ t n j)
    (ht : ∀ j, Tendsto (fun n => t n j) atTop (𝓝 0)) :
    Tendsto (fun n => ∑' j : ℕ, (2 : ℝ) ^ (-(j + 1 : ℤ)) * min 1 (t n j)) atTop (𝓝 0) := by
  have hb : ∀ (n j : ℕ), ‖(2 : ℝ) ^ (-(j + 1 : ℤ)) * min 1 (t n j)‖ ≤ (2 : ℝ) ^ (-(j + 1 : ℤ)) := by
    intro n j
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (two_zpow_neg_succ_pos j).le (le_min zero_le_one (h0 n j)))]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_left 1 (t n j)) (two_zpow_neg_succ_pos j).le
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence (f := fun (n j : ℕ) => (2 : ℝ) ^ (-(j + 1 : ℤ)) * min 1 (t n j)) (g := fun _ => (0 : ℝ)) summable_two_zpow_neg_succ
    (fun (j : ℕ) => by simpa using (tendsto_const_nhds.mul (tendsto_const_nhds.min (ht j)) : Tendsto (fun n => (2 : ℝ) ^ (-(j + 1 : ℤ)) * min 1 (t n j)) atTop (𝓝 ((2 : ℝ) ^ (-(j + 1 : ℤ)) * min 1 0)))) (Eventually.of_forall hb)

/-- `eq:ICMm`, `eq:CICMm`: a weighted capped series of continuous nonnegative functions is continuous. -/
theorem continuous_tsum_two_zpow_mul_min_one {β : Type*} [TopologicalSpace β]
    {t : ℕ → β → ℝ} (ht : ∀ j, Continuous (t j)) (h0 : ∀ j b, 0 ≤ t j b) :
    Continuous fun b => ∑' j : ℕ, (2 : ℝ) ^ (-(j + 1 : ℤ)) * min 1 (t j b) := by
  apply continuous_tsum (fun j => continuous_const.mul (continuous_const.min (ht j))) summable_two_zpow_neg_succ
  intro j b
  change ‖(2 : ℝ) ^ (-(j + 1 : ℤ)) * min 1 (t j b)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (two_zpow_neg_succ_pos j).le (le_min zero_le_one (h0 j b)))]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_left 1 (t j b)) (two_zpow_neg_succ_pos j).le

/-- `eq:ICMm`, `eq:CICMm`: if `w * min 1 (t n)` is bounded by a null sequence, then `t n → 0`. -/
theorem tendsto_zero_of_mul_min_one_le {t e : ℕ → ℝ} {w : ℝ} (hw : 0 < w)
    (h0 : ∀ n, 0 ≤ t n) (he : Tendsto e atTop (𝓝 0)) (h : ∀ n, w * min 1 (t n) ≤ e n) :
    Tendsto t atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  have hevent := he.eventually (gt_mem_nhds (mul_pos hw (lt_min one_pos hε)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hevent
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 n)]
  by_contra hc
  have hm := mul_le_mul_of_nonneg_left (min_le_min_left 1 (not_lt.1 hc)) hw.le
  linarith [h n, hN n hn]

/-- `eq:ICMm`, `eq:CICMm`: if `w * min 1 (t p q)` is bounded by a Cauchy-small `D p q`, then so is `t p q`. -/
theorem eventually_lt_of_mul_min_one_le {t D : ℕ → ℕ → ℝ} {w : ℝ} (hw : 0 < w)
    (hD : ∀ ε > 0, ∃ N, ∀ p ≥ N, ∀ q ≥ N, D p q < ε)
    (h : ∀ p q, w * min 1 (t p q) ≤ D p q) :
    ∀ ε > 0, ∃ N, ∀ p ≥ N, ∀ q ≥ N, t p q < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := hD (w * min 1 ε) (mul_pos hw (lt_min one_pos hε))
  refine ⟨N, fun p hp q hq => ?_⟩
  by_contra hcon
  have h1 : min 1 ε ≤ min 1 (t p q) := min_le_min_left 1 (not_lt.1 hcon)
  have h2 := (mul_le_mul_of_nonneg_left h1 hw.le).trans (h p q)
  linarith [hN p hp q hq]

/-- `eq:ICMm`, `eq:CICMm`: a coordinate controlled by a Cauchy-small distance is a Cauchy sequence. -/
theorem cauchySeq_of_mul_min_one_abs_le {u : ℕ → ℝ} {w : ℝ} (hw : 0 < w) {D : ℕ → ℕ → ℝ}
    (hD : ∀ ε > 0, ∃ N, ∀ p ≥ N, ∀ q ≥ N, D p q < ε)
    (h : ∀ p q, w * min 1 |u p - u q| ≤ D p q) : CauchySeq u := by
  apply Metric.cauchySeq_iff.2
  simpa only [Real.dist_eq] using eventually_lt_of_mul_min_one_le hw hD h

/-- `eq:ICMm`, `eq:CICMm`: a sequence uniformly approximated by convergent sequences converges. -/
theorem tendsto_of_forall_approx {u : ℕ → ℝ} {L : ℝ}
    (h : ∀ ε > 0, ∃ v : ℕ → ℝ, ∃ M : ℝ, Tendsto v atTop (𝓝 M) ∧ (∀ n, |u n - v n| ≤ ε) ∧
      |L - M| ≤ ε) :
    Tendsto u atTop (𝓝 L) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨v, M, hv, huv, hLM⟩ := h (ε / 4) (by linarith)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hv (ε / 4) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  have ht := abs_sub_le (u n) (v n) L
  have ht2 := abs_sub_le (v n) M L
  simp only [Real.dist_eq] at hN ⊢
  rw [abs_sub_comm L M] at hLM
  linarith [huv n, hN n hn]

/-- `eq:ICMm`, `eq:CICMm`: a sequence uniformly approximated by Cauchy sequences is Cauchy. -/
theorem cauchySeq_of_forall_approx {u : ℕ → ℝ}
    (h : ∀ ε > 0, ∃ v : ℕ → ℝ, CauchySeq v ∧ ∀ n, |u n - v n| ≤ ε) : CauchySeq u := by
  apply Metric.cauchySeq_iff.2
  intro ε hε
  obtain ⟨v, hv, huv⟩ := h (ε / 4) (by linarith)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hv (ε / 4) (by linarith)
  refine ⟨N, fun p hp q hq => ?_⟩
  have ht := abs_sub_le (u p) (v p) (u q)
  have ht2 := abs_sub_le (v p) (v q) (u q)
  simp only [Real.dist_eq] at hN ⊢
  have hqv := huv q
  rw [abs_sub_comm (u q) (v q)] at hqv
  linarith [huv p, hqv, hN p hp q hq]

/-- `eq:ICMm`, `eq:CICMm`: a real Cauchy sequence is bounded above. -/
theorem exists_forall_le_of_cauchySeq {u : ℕ → ℝ} (hu : CauchySeq u) : ∃ A, ∀ n, u n ≤ A :=
  by
  obtain ⟨R, _, hR⟩ := cauchySeq_bdd hu
  refine ⟨u 0 + R, fun n => ?_⟩
  have hh := hR n 0
  rw [Real.dist_eq] at hh
  linarith [le_abs_self (u n - u 0)]

end GreensCDRP

end
