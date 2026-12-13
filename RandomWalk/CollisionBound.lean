module

public import RandomWalk.Basic
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import RandomWalk.Counting
import RandomWalk.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Fin.Tuple
import Mathlib.Tactic

/-!
# Simple random walk: collision moments of two bridges

For two independent uniform bridges of length `m`, let `L*` count the interior times
`1 ≤ i ≤ m - 1` at which they meet. The average of `choose (L*, k)` is at most
`C^(k+1) m^(k/2) Γ(1/2)^(k+1) / Γ((k+1)/2)` with one absolute constant `C` (the proof gives
`C = 4`). This is the hard part of the norm bound of the discrete kernel (`pos_L2`).

Proof: `choose (L*, k)` counts the `k`-sets of meeting times. For a fixed bridge, the proportion
of bridges through `k` given sites is at most `√(π m) ∏_j g_j^{-1/2}` over the `k + 1` gaps
`g_j` (visit-probability formula, `p_g ≤ g^{-1/2}`, `p_m(0) ≥ (π m)^{-1/2}`). The Dirichlet sum
of these gap products is at most `4^k m^{(k-1)/2} / √(k!)`, by induction on `k` with a discrete
Beta bound. Finally `Γ((k+1)/2) ≤ 2 √(k!)` by log-convexity of `Γ`.

Origin: Run 093 (item `rw_CB`, proposed by the intake audit IPDa as the hard core of `pos_L2`).
-/

open scoped BigOperators
open Finset

public section

namespace RandomWalk

/-! ### Elementary sums -/

/-- `∑_{c < n} (c + 1)^{-1/2} ≤ 2 √n`. -/
private lemma sum_inv_sqrt_succ_le (n : ℕ) :
    ∑ c ∈ range n, (Real.sqrt ((c : ℝ) + 1))⁻¹ ≤ 2 * Real.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hb : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hab : Real.sqrt ((n : ℝ) + 1) ^ 2 - Real.sqrt (n : ℝ) ^ 2 = 1 := by
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    have key : (Real.sqrt ((n : ℝ) + 1))⁻¹ ≤
        2 * (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ)) := by
      rw [inv_eq_one_div, div_le_iff₀ hb]
      nlinarith [sq_nonneg (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ))]
    push_cast
    linarith

/-- Bernoulli's inequality in difference form: `(γ + 1) c^γ ≤ (c + 1)^{γ+1} - c^{γ+1}`. -/
private lemma mul_rpow_le_sub {γ : ℝ} (hγ : 0 ≤ γ) {c : ℝ} (hc : 0 ≤ c) :
    (γ + 1) * c ^ γ ≤ (c + 1) ^ (γ + 1) - c ^ (γ + 1) := by
  rcases hc.eq_or_lt with rfl | hc
  · rw [zero_add, Real.one_rpow, Real.zero_rpow (show γ + 1 ≠ 0 by linarith)]
    rcases hγ.eq_or_lt with rfl | hγ
    · simp
    · rw [Real.zero_rpow hγ.ne']; norm_num
  · have hinv : 0 < c⁻¹ := inv_pos.mpr hc
    have hB := one_add_mul_self_le_rpow_one_add (s := c⁻¹) (by linarith) (p := γ + 1)
      (by linarith)
    have h1 : (1 + c⁻¹) ^ (γ + 1) * c ^ (γ + 1) = (c + 1) ^ (γ + 1) := by
      rw [← Real.mul_rpow (by positivity) hc.le]
      congr 1
      field_simp
    have h2 : c ^ (γ + 1) = c ^ γ * c := Real.rpow_add_one hc.ne' γ
    have hpos : 0 < c ^ (γ + 1) := Real.rpow_pos_of_pos hc _
    have h3 := mul_le_mul_of_nonneg_right hB hpos.le
    rw [h1] at h3
    have h4 : (1 + (γ + 1) * c⁻¹) * c ^ (γ + 1) = c ^ (γ + 1) + (γ + 1) * c ^ γ := by
      rw [h2]; field_simp
    linarith

/-- `∑_{c < M} c^γ ≤ M^{γ+1} / (γ + 1)` for `γ ≥ 0`. -/
private lemma sum_rpow_le {γ : ℝ} (hγ : 0 ≤ γ) (M : ℕ) :
    ∑ c ∈ range M, (c : ℝ) ^ γ ≤ (M : ℝ) ^ (γ + 1) / (γ + 1) := by
  rw [le_div_iff₀ (by linarith), sum_mul]
  have htel := Finset.sum_range_sub (fun c : ℕ => (c : ℝ) ^ (γ + 1)) M
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero,
    Real.zero_rpow (show γ + 1 ≠ 0 by linarith), sub_zero] at htel
  rw [← htel]
  refine sum_le_sum fun c _ => ?_
  rw [mul_comm]
  exact mul_rpow_le_sub hγ (Nat.cast_nonneg c)

/-- `a⁻¹ b⁻¹ ≤ s⁻¹ (a⁻¹ + b⁻¹)` when `0 < s ≤ a + b`. -/
private lemma inv_mul_inv_le {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (hsab : s ≤ a + b) : a⁻¹ * b⁻¹ ≤ s⁻¹ * (a⁻¹ + b⁻¹) := by
  rw [show s⁻¹ * (a⁻¹ + b⁻¹) = (a + b) / (s * a * b) by field_simp; ring,
    show a⁻¹ * b⁻¹ = 1 / (a * b) by field_simp,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hsab (le_of_lt (mul_pos ha hb))]

/-- The discrete Beta bound behind the Dirichlet sums:
`∑_{b=1}^{n} b^{-1/2} (n + 1 - b)^{(k-1)/2} ≤ 4 (n + 1)^{k/2} / √(k + 1)`. -/
private lemma key_sum (n k : ℕ) :
    ∑ c ∈ range n, (Real.sqrt ((c : ℝ) + 1))⁻¹ * ((n - c : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2) ≤
      4 * ((n : ℝ) + 1) ^ ((k : ℝ) / 2) / Real.sqrt ((k : ℝ) + 1) := by
  have hM : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsM : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr hM
  have hS := sum_inv_sqrt_succ_le n
  have hsn : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hrefl : ∑ c ∈ range n, (Real.sqrt (((n - c : ℕ) : ℝ)))⁻¹ =
        ∑ c ∈ range n, (Real.sqrt ((c : ℝ) + 1))⁻¹ := by
      rw [← Finset.sum_range_reflect (fun c : ℕ => (Real.sqrt ((c : ℝ) + 1))⁻¹) n]
      refine sum_congr rfl fun c hc => ?_
      have hc' := mem_range.mp hc
      have : ((n - c : ℕ) : ℝ) = ((n - 1 - c : ℕ) : ℝ) + 1 := by
        rw [← Nat.cast_add_one]; congr 1; omega
      rw [this]
    have hterm : ∀ c ∈ range n,
        (Real.sqrt ((c : ℝ) + 1))⁻¹ * ((n - c : ℕ) : ℝ) ^ ((((0 : ℕ) : ℝ) - 1) / 2) ≤
          (Real.sqrt ((n : ℝ) + 1))⁻¹ *
            ((Real.sqrt ((c : ℝ) + 1))⁻¹ + (Real.sqrt (((n - c : ℕ) : ℝ)))⁻¹) := by
      intro c hc
      have hc' := mem_range.mp hc
      have hx : (0 : ℝ) < (c : ℝ) + 1 := by positivity
      have hy : (0 : ℝ) < ((n - c : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - c)
      have hxy : (c : ℝ) + 1 + ((n - c : ℕ) : ℝ) = (n : ℝ) + 1 := by
        rw [Nat.cast_sub hc'.le]; ring
      have hrpow : ((n - c : ℕ) : ℝ) ^ ((((0 : ℕ) : ℝ) - 1) / 2) =
          (Real.sqrt ((n - c : ℕ) : ℝ))⁻¹ := by
        rw [show (((0 : ℕ) : ℝ) - 1) / 2 = -(1 / 2) by norm_num, Real.rpow_neg hy.le,
          Real.sqrt_eq_rpow]
      rw [hrpow, ← hxy]
      have hsx := Real.sqrt_pos.mpr hx
      have hsy := Real.sqrt_pos.mpr hy
      refine inv_mul_inv_le hsx hsy (Real.sqrt_pos.mpr (by positivity)) ?_
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [Real.sq_sqrt hx.le, Real.sq_sqrt hy.le, mul_pos hsx hsy]
    calc _ ≤ ∑ c ∈ range n, (Real.sqrt ((n : ℝ) + 1))⁻¹ *
            ((Real.sqrt ((c : ℝ) + 1))⁻¹ + (Real.sqrt (((n - c : ℕ) : ℝ)))⁻¹) :=
          sum_le_sum hterm
      _ = (Real.sqrt ((n : ℝ) + 1))⁻¹ * (2 * ∑ c ∈ range n, (Real.sqrt ((c : ℝ) + 1))⁻¹) := by
          rw [← mul_sum, sum_add_distrib, hrefl]; ring
      _ ≤ (Real.sqrt ((n : ℝ) + 1))⁻¹ * (2 * (2 * Real.sqrt ((n : ℝ) + 1))) := by
          gcongr; linarith
      _ = 4 * ((n : ℝ) + 1) ^ (((0 : ℕ) : ℝ) / 2) / Real.sqrt (((0 : ℕ) : ℝ) + 1) := by
          field_simp
          norm_num
  · set γ : ℝ := ((k : ℝ) - 1) / 2 with hγdef
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hγ : 0 ≤ γ := by rw [hγdef]; linarith
    set M : ℝ := (n : ℝ) + 1 with hMdef
    set K : ℝ := (k : ℝ) + 1 with hKdef
    have hK : 0 < K := by positivity
    have hterm : ∀ c ∈ range n, (Real.sqrt ((c : ℝ) + 1))⁻¹ * ((n - c : ℕ) : ℝ) ^ γ ≤
        M ^ γ * (if (k + 1) * (c + 1) ≤ n + 1 then (Real.sqrt ((c : ℝ) + 1))⁻¹ else 0) +
          Real.sqrt (K / M) * ((n - c : ℕ) : ℝ) ^ γ := by
      intro c hc
      have hc' := mem_range.mp hc
      have hy0 : (0 : ℝ) ≤ ((n - c : ℕ) : ℝ) := Nat.cast_nonneg _
      have hyM : ((n - c : ℕ) : ℝ) ≤ M := by
        rw [hMdef, Nat.cast_sub hc'.le]; linarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
      have hx : (0 : ℝ) < (c : ℝ) + 1 := by positivity
      split_ifs with h
      · have h1 : ((n - c : ℕ) : ℝ) ^ γ ≤ M ^ γ := Real.rpow_le_rpow hy0 hyM hγ
        have h2 : 0 ≤ Real.sqrt (K / M) * ((n - c : ℕ) : ℝ) ^ γ := by positivity
        have h3 : 0 ≤ (Real.sqrt ((c : ℝ) + 1))⁻¹ := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h1 h3]
      · have h' : ((n : ℝ) + 1) < ((k : ℝ) + 1) * ((c : ℝ) + 1) := by
          exact_mod_cast not_le.mp h
        have h1 : (Real.sqrt ((c : ℝ) + 1))⁻¹ ≤ Real.sqrt (K / M) := by
          rw [← Real.sqrt_inv]
          apply Real.sqrt_le_sqrt
          rw [inv_eq_one_div, div_le_div_iff₀ hx hM]
          linarith
        rw [mul_zero, zero_add]
        exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hy0 _)
    have hsum1 : ∑ c ∈ range n,
        (if (k + 1) * (c + 1) ≤ n + 1 then (Real.sqrt ((c : ℝ) + 1))⁻¹ else 0) ≤
          2 * Real.sqrt (M / K) := by
      rw [← Finset.sum_filter]
      calc ∑ c ∈ (range n).filter (fun c => (k + 1) * (c + 1) ≤ n + 1),
            (Real.sqrt ((c : ℝ) + 1))⁻¹
          ≤ ∑ c ∈ range ((n + 1) / (k + 1)), (Real.sqrt ((c : ℝ) + 1))⁻¹ := by
            apply sum_le_sum_of_subset_of_nonneg
            · intro c hc
              rw [mem_filter] at hc
              rw [mem_range]
              have := (Nat.le_div_iff_mul_le (by omega : 0 < k + 1)).mpr
                (by rw [Nat.mul_comm]; exact hc.2 : (c + 1) * (k + 1) ≤ n + 1)
              omega
            · intros; positivity
        _ ≤ 2 * Real.sqrt (((n + 1) / (k + 1) : ℕ) : ℝ) := sum_inv_sqrt_succ_le _
        _ ≤ 2 * Real.sqrt (M / K) := by
            gcongr
            have := (Nat.cast_div_le : ((((n + 1) / (k + 1)) : ℕ) : ℝ) ≤
              ((n + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))
            push_cast at this
            exact this
    have hsum2 : ∑ c ∈ range n, ((n - c : ℕ) : ℝ) ^ γ ≤ M ^ (γ + 1) / (γ + 1) := by
      have hrefl : ∑ c ∈ range (n + 1), ((n - c : ℕ) : ℝ) ^ γ =
          ∑ c ∈ range (n + 1), (c : ℝ) ^ γ := by
        rw [← Finset.sum_range_reflect (fun c : ℕ => (c : ℝ) ^ γ) (n + 1)]
        refine sum_congr rfl fun c _ => ?_
        rw [show n + 1 - 1 - c = n - c by omega]
      calc ∑ c ∈ range n, ((n - c : ℕ) : ℝ) ^ γ
          ≤ ∑ c ∈ range (n + 1), ((n - c : ℕ) : ℝ) ^ γ := by
            rw [sum_range_succ]
            have : 0 ≤ ((n - n : ℕ) : ℝ) ^ γ := Real.rpow_nonneg (Nat.cast_nonneg _) _
            linarith
        _ = ∑ c ∈ range (n + 1), (c : ℝ) ^ γ := hrefl
        _ ≤ ((n + 1 : ℕ) : ℝ) ^ (γ + 1) / (γ + 1) := sum_rpow_le hγ (n + 1)
        _ = M ^ (γ + 1) / (γ + 1) := by rw [hMdef]; push_cast; rfl
    have hfinal : M ^ γ * (2 * Real.sqrt (M / K)) +
        Real.sqrt (K / M) * (M ^ (γ + 1) / (γ + 1)) =
          4 * M ^ ((k : ℝ) / 2) / Real.sqrt K := by
      have hr := Real.sqrt_pos.mpr hM
      have hq := Real.sqrt_pos.mpr hK
      have e1 : Real.sqrt (M / K) = Real.sqrt M / Real.sqrt K := Real.sqrt_div hM.le K
      have e2 : Real.sqrt (K / M) = Real.sqrt K / Real.sqrt M := Real.sqrt_div hK.le M
      have e3 : M ^ (γ + 1) = M ^ γ * Real.sqrt M ^ 2 := by
        rw [Real.rpow_add_one hM.ne', Real.sq_sqrt hM.le]
      have e4 : γ + 1 = Real.sqrt K ^ 2 / 2 := by
        rw [Real.sq_sqrt hK.le, hγdef, hKdef]; ring
      have e5 : M ^ ((k : ℝ) / 2) = M ^ γ * Real.sqrt M := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hM, hγdef]; congr 1; ring
      rw [e1, e2, e3, e4, e5]
      field_simp
      ring
    calc _ ≤ ∑ c ∈ range n,
          (M ^ γ * (if (k + 1) * (c + 1) ≤ n + 1 then (Real.sqrt ((c : ℝ) + 1))⁻¹ else 0) +
            Real.sqrt (K / M) * ((n - c : ℕ) : ℝ) ^ γ) := sum_le_sum hterm
      _ = M ^ γ * ∑ c ∈ range n,
            (if (k + 1) * (c + 1) ≤ n + 1 then (Real.sqrt ((c : ℝ) + 1))⁻¹ else 0) +
          Real.sqrt (K / M) * ∑ c ∈ range n, ((n - c : ℕ) : ℝ) ^ γ := by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ M ^ γ * (2 * Real.sqrt (M / K)) + Real.sqrt (K / M) * (M ^ (γ + 1) / (γ + 1)) := by
            gcongr
      _ = _ := hfinal

/-- `Γ((k + 1)/2) ≤ 2 √(k!)`, from the log-convexity of `Γ`. -/
private lemma gamma_half_le (k : ℕ) :
    Real.Gamma (((k : ℝ) + 1) / 2) ≤ 2 * Real.sqrt (k.factorial : ℝ) := by
  have h1 := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := (k : ℝ) + 2) (t := 1)
    (a := 1 / 2) (b := 1 / 2) (by positivity) one_pos (by norm_num) (by norm_num) (by norm_num)
  rw [Real.Gamma_one, Real.one_rpow,
    show (1 / 2 : ℝ) * ((k : ℝ) + 2) + 1 / 2 * 1 = ((k : ℝ) + 1) / 2 + 1 by ring, mul_one,
    Real.Gamma_add_one (by positivity)] at h1
  have h3 : Real.Gamma ((k : ℝ) + 2) = (((k + 1).factorial : ℕ) : ℝ) := by
    rw [show (k : ℝ) + 2 = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]
  rw [h3, ← Real.sqrt_eq_rpow, Nat.factorial_succ, Nat.cast_mul,
    Real.sqrt_mul (by positivity)] at h1
  have hF : 0 ≤ Real.sqrt (k.factorial : ℝ) := Real.sqrt_nonneg _
  have hr : 1 ≤ Real.sqrt (((k + 1 : ℕ) : ℝ)) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by simp)
  have hr2 : Real.sqrt (((k + 1 : ℕ) : ℝ)) ^ 2 = (k : ℝ) + 1 := by
    rw [Real.sq_sqrt (by positivity)]; push_cast; ring
  have hG := Real.Gamma_pos_of_pos (show (0 : ℝ) < ((k : ℝ) + 1) / 2 by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hr hF, mul_pos (zero_lt_one.trans_le hr) hG]

/-! ### Gap weights and the discrete Dirichlet bound -/

/-- The gap weight `∏_j (t_{j+1} - t_j)^{-1/2}` of the times `t = (s, i_1, …, i_k, m)`. A gap
`0` (in particular a decreasing pair, by truncated subtraction) makes the weight `0`. -/
private noncomputable def gapWeight (m k s : ℕ) (i : Fin k → ℕ) : ℝ :=
  ∏ j : Fin (k + 1), (Real.sqrt ((((Fin.cons s (Fin.snoc i m) : Fin (k + 2) → ℕ) j.succ -
    (Fin.cons s (Fin.snoc i m) : Fin (k + 2) → ℕ) j.castSucc : ℕ) : ℝ)))⁻¹

private lemma gapWeight_nonneg (m k s : ℕ) (i : Fin k → ℕ) : 0 ≤ gapWeight m k s i := by
  unfold gapWeight; positivity

private lemma gapWeight_zero (m s : ℕ) (i : Fin 0 → ℕ) :
    gapWeight m 0 s i = (Real.sqrt ((m - s : ℕ) : ℝ))⁻¹ := by
  unfold gapWeight
  rw [Fin.prod_univ_one]
  rfl

private lemma gapWeight_cons (m k s a : ℕ) (i : Fin k → ℕ) :
    gapWeight m (k + 1) s (Fin.cons a i) =
      (Real.sqrt ((a - s : ℕ) : ℝ))⁻¹ * gapWeight m k a i := by
  unfold gapWeight
  rw [Fin.prod_univ_succ, ← Fin.cons_snoc_eq_snoc_cons]
  congr 1

/-- The Dirichlet sum `∑_{s < i_1 < ⋯ < i_k < m} ∏_j (t_{j+1} - t_j)^{-1/2}`, written as a sum
over all tuples (the others have weight `0`). -/
private noncomputable def gapSum (m k s : ℕ) : ℝ :=
  ∑ i : Fin k → Fin m, gapWeight m k s (fun j => (i j : ℕ))

private lemma gapSum_succ (m k s : ℕ) :
    gapSum m (k + 1) s = ∑ a : Fin m, (Real.sqrt ((a - s : ℕ) : ℝ))⁻¹ * gapSum m k a := by
  unfold gapSum
  rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Fin m)).sum_comp, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun a => ?_
  rw [mul_sum]
  refine Fintype.sum_congr _ _ fun i => ?_
  have : (fun j => ((Fin.consEquiv (fun _ : Fin (k + 1) => Fin m) (a, i) j : Fin m) : ℕ)) =
      Fin.cons (a : ℕ) (fun j => (i j : ℕ)) := by
    funext j
    refine Fin.cases ?_ ?_ j <;> simp [Fin.consEquiv_apply]
  rw [this, gapWeight_cons]

/-- The discrete Dirichlet bound: `gapSum m k s ≤ 4^k (m - s)^{(k-1)/2} / √(k!)`. -/
private lemma gapSum_le (m k : ℕ) : ∀ s, s < m →
    gapSum m k s ≤ 4 ^ k * ((m - s : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2) /
      Real.sqrt (k.factorial : ℝ) := by
  induction k with
  | zero =>
    intro s hs
    have hpos : (0 : ℝ) < ((m - s : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - s)
    unfold gapSum
    simp only [Finset.univ_unique, Finset.sum_singleton, gapWeight_zero, pow_zero, one_mul,
      Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, div_one, Nat.cast_zero]
    rw [show ((0 : ℝ) - 1) / 2 = -(1 / 2) by norm_num, Real.rpow_neg hpos.le,
      ← Real.sqrt_eq_rpow]
  | succ k ih =>
    intro s hs
    obtain ⟨n, rfl⟩ : ∃ n, m = s + 1 + n := ⟨m - s - 1, by omega⟩
    rw [gapSum_succ]
    have hF : 0 < Real.sqrt (k.factorial : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos k)
    refine (sum_le_sum fun (a : Fin (s + 1 + n)) _ =>
      mul_le_mul_of_nonneg_left (ih a a.2) (by positivity)).trans ?_
    have hrange := Fin.sum_univ_eq_sum_range (fun a : ℕ => (Real.sqrt ((a - s : ℕ) : ℝ))⁻¹ *
      (4 ^ k * ((s + 1 + n - a : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2) /
        Real.sqrt (k.factorial : ℝ))) (s + 1 + n)
    rw [hrange, sum_range_add]
    have hzero : ∑ a ∈ range (s + 1), (Real.sqrt ((a - s : ℕ) : ℝ))⁻¹ *
        (4 ^ k * ((s + 1 + n - a : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2) /
          Real.sqrt (k.factorial : ℝ)) = 0 := by
      refine sum_eq_zero fun a ha => ?_
      rw [show a - s = 0 by have := mem_range.mp ha; omega]
      simp
    rw [hzero, zero_add]
    have hshift : ∀ c ∈ range n, (Real.sqrt ((s + 1 + c - s : ℕ) : ℝ))⁻¹ *
        (4 ^ k * ((s + 1 + n - (s + 1 + c) : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2) /
          Real.sqrt (k.factorial : ℝ)) =
        4 ^ k / Real.sqrt (k.factorial : ℝ) *
          ((Real.sqrt ((c : ℝ) + 1))⁻¹ * ((n - c : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2)) := by
      intro c _
      rw [show s + 1 + c - s = c + 1 by omega, show s + 1 + n - (s + 1 + c) = n - c by omega]
      push_cast
      ring
    rw [sum_congr rfl hshift, ← mul_sum]
    calc 4 ^ k / Real.sqrt (k.factorial : ℝ) * ∑ c ∈ range n,
          (Real.sqrt ((c : ℝ) + 1))⁻¹ * ((n - c : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2)
        ≤ 4 ^ k / Real.sqrt (k.factorial : ℝ) *
          (4 * ((n : ℝ) + 1) ^ ((k : ℝ) / 2) / Real.sqrt ((k : ℝ) + 1)) := by
          gcongr; exact key_sum n k
      _ = 4 ^ (k + 1) * ((s + 1 + n - s : ℕ) : ℝ) ^ ((((k + 1 : ℕ) : ℝ) - 1) / 2) /
          Real.sqrt ((k + 1).factorial : ℝ) := by
          rw [show s + 1 + n - s = n + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
            Real.sqrt_mul (by positivity)]
          push_cast
          rw [show ((k : ℝ) + 1 - 1) / 2 = (k : ℝ) / 2 by ring]
          field_simp
          ring

/-! ### From collisions to gap weights -/

private lemma strictMono_times {m k s : ℕ} {ι : Fin k → ℕ} (hι : StrictMono ι)
    (hs : ∀ j, s < ι j) (hm : ∀ j, ι j < m) (hsm : s < m) :
    StrictMono (Fin.cons s (Fin.snoc ι m) : Fin (k + 2) → ℕ) := by
  have hsnoc : StrictMono (Fin.snoc ι m : Fin (k + 1) → ℕ) := fun x y h => by
    obtain ⟨x, rfl⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_last_of_lt h)
    rcases y.eq_castSucc_or_eq_last with ⟨y, rfl⟩ | rfl
    · simpa using hι (Fin.castSucc_lt_castSucc_iff.mp h)
    · rw [Fin.snoc_castSucc, Fin.snoc_last]; exact hm x
  refine Fin.strictMono_cons.mpr ⟨fun j => ?_, hsnoc⟩
  rcases j.eq_castSucc_or_eq_last with ⟨j, rfl⟩ | rfl
  · rw [Fin.snoc_castSucc]; exact hs j
  · rw [Fin.snoc_last]; exact hsm

/-- For strictly increasing times in `(0, m)`, the visit probability of a bridge is at most
`√(π m)` times the gap weight. -/
private lemma visit_le {m k : ℕ} (hm2 : 2 ≤ m) (hme : Even m) (ι : Fin k → ℕ) (z : Fin k → ℤ)
    (ht : StrictMono (Fin.cons 0 (Fin.snoc ι m) : Fin (k + 2) → ℕ)) :
    walkVisitProbability m k ι z ≤ Real.sqrt (Real.pi * m) * gapWeight m k 0 ι := by
  have hp0 := walkProbability_zero_pos hme
  have hlow := inv_sqrt_pi_mul_le_walkProbability_zero hm2 hme
  have hs : 0 < Real.sqrt (Real.pi * m) := Real.sqrt_pos.mpr (by positivity)
  have hone : 1 ≤ Real.sqrt (Real.pi * m) * walkProbability m 0 := by
    calc (1 : ℝ) = Real.sqrt (Real.pi * m) * (Real.sqrt (Real.pi * m))⁻¹ :=
          (mul_inv_cancel₀ hs.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow hs.le
  have hgw := gapWeight_nonneg m k 0 ι
  unfold walkVisitProbability
  dsimp only
  rw [div_le_iff₀ hp0]
  calc _ ≤ gapWeight m k 0 ι := by
        unfold gapWeight
        refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
        · unfold walkProbability; positivity
        · apply walkProbability_le_inv_sqrt
          have := ht (Fin.castSucc_lt_succ (i := j))
          omega
    _ = gapWeight m k 0 ι * 1 := (mul_one _).symm
    _ ≤ gapWeight m k 0 ι * (Real.sqrt (Real.pi * m) * walkProbability m 0) :=
        mul_le_mul_of_nonneg_left hone hgw
    _ = _ := by ring

/-- `C(|S ∩ P|, k) = #{I ⊆ S : |I| = k, P on I}`. -/
private lemma choose_card_filter_eq (S : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (k : ℕ) :
    (((S.filter P).card.choose k : ℕ) : ℝ) =
      ∑ I ∈ S.powersetCard k, (if ∀ i ∈ I, P i then (1 : ℝ) else 0) := by
  have hset : (S.filter P).powersetCard k = (S.powersetCard k).filter (fun I => ∀ i ∈ I, P i) := by
    ext I
    simp only [mem_powersetCard, mem_filter, subset_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun x hx => (h1 hx).1, h2⟩, fun x hx => (h1 hx).2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨fun x hx => ⟨h1 hx, h3 x hx⟩, h2⟩
  rw [← card_powersetCard, hset, sum_boole]

/-- The increasing enumeration of a `k`-set (junk `0` otherwise). -/
private noncomputable def sortedTuple (k : ℕ) (I : Finset ℕ) : Fin k → ℕ :=
  fun j => if h : I.card = k then I.orderEmbOfFin h j else 0

/-- For a `k`-subset `I` of `[1, m - 1]`, the proportion of bridges meeting a fixed bridge `e` at
every time of `I` is at most `√(π m)` times the gap weight of `I`. -/
private lemma expect_meet_le {m : ℕ} (hm2 : 2 ≤ m) (hme : Even m) {k : ℕ} (e : Fin m → Bool)
    {I : Finset ℕ} (hI : I ∈ (Icc 1 (m - 1)).powersetCard k) :
    𝔼 f ∈ walkBridges m, (if ∀ i ∈ I, walkPosition e i = walkPosition f i then (1 : ℝ) else 0) ≤
      Real.sqrt (Real.pi * m) * gapWeight m k 0 (sortedTuple k I) := by
  obtain ⟨hIS, hIk⟩ := mem_powersetCard.mp hI
  have hι : sortedTuple k I = fun j => I.orderEmbOfFin hIk j := by
    funext j; simp [sortedTuple, hIk]
  rw [hι]
  set ι : Fin k → ℕ := fun j => I.orderEmbOfFin hIk j with hιdef
  have hιmem : ∀ j, ι j ∈ I := fun j => orderEmbOfFin_mem I hIk j
  have hιS : ∀ j, 1 ≤ ι j ∧ ι j ≤ m - 1 := fun j => mem_Icc.mp (hIS (hιmem j))
  have hmono : StrictMono ι := (I.orderEmbOfFin hIk).strictMono
  have hevent : ∀ f : Fin m → Bool, (∀ i ∈ I, walkPosition e i = walkPosition f i) ↔
      ∀ j, walkPosition f (ι j) = walkPosition e (ι j) := by
    intro f
    constructor
    · intro h j; exact (h _ (hιmem j)).symm
    · intro h i hi
      have hi' : i ∈ Set.range (I.orderEmbOfFin hIk) := by rw [range_orderEmbOfFin]; exact hi
      obtain ⟨j, rfl⟩ := hi'
      exact (h j).symm
  rw [expect_eq_sum_div_card, sum_boole, filter_congr (fun f _ => hevent f),
    ← walkVisitProbability_eq_card_div m k ι (fun j => walkPosition e (ι j)) hmono.monotone
      (fun j => by have := hιS j; omega)]
  exact visit_le hm2 hme ι _ (strictMono_times hmono (fun j => (hιS j).1)
    (fun j => by have := hιS j; omega) (by omega))

/-- The collision moment of two bridges of even length `m ≥ 2` is at most `√(π m)` times the
Dirichlet sum. -/
private lemma expect_choose_le_gapSum {m : ℕ} (hm2 : 2 ≤ m) (hme : Even m) (k : ℕ) :
    (𝔼 e ∈ walkBridges m, 𝔼 f ∈ walkBridges m,
        (Nat.choose ((Finset.Icc 1 (m - 1)).filter
          (fun i => walkPosition e i = walkPosition f i)).card k : ℝ)) ≤
      Real.sqrt (Real.pi * m) * gapSum m k 0 := by
  have hm0 : 0 < m := by omega
  refine expect_le (walkBridges_nonempty hme) fun e _ => ?_
  simp_rw [choose_card_filter_eq]
  rw [expect_sum_comm]
  have hlt : ∀ J ∈ (Icc 1 (m - 1)).powersetCard k, ∀ j, sortedTuple k J j < m := by
    intro J hJ j
    obtain ⟨hJS, hJk⟩ := mem_powersetCard.mp hJ
    have := mem_Icc.mp (hJS (orderEmbOfFin_mem J hJk j))
    simp only [sortedTuple, hJk, dite_true]
    omega
  have himg : ∀ J ∈ (Icc 1 (m - 1)).powersetCard k, univ.image (sortedTuple k J) = J := by
    intro J hJ
    have hJk := (mem_powersetCard.mp hJ).2
    have : sortedTuple k J = ⇑(J.orderEmbOfFin hJk) := by funext j; simp [sortedTuple, hJk]
    rw [this, image_orderEmbOfFin_univ]
  calc _ ≤ ∑ I ∈ (Icc 1 (m - 1)).powersetCard k,
        Real.sqrt (Real.pi * m) * gapWeight m k 0 (sortedTuple k I) :=
        sum_le_sum fun I hI => expect_meet_le hm2 hme e hI
    _ ≤ ∑ i : Fin k → Fin m, Real.sqrt (Real.pi * m) * gapWeight m k 0 (fun j => (i j : ℕ)) := by
        refine sum_le_sum_of_injOn
          (fun I j => (⟨sortedTuple k I j % m, Nat.mod_lt _ hm0⟩ : Fin m)) ?_ (subset_univ _) ?_ ?_
        · intro I hI I' hI' hII'
          have heq : sortedTuple k I = sortedTuple k I' := by
            funext j
            have := congrArg (fun g : Fin k → Fin m => ((g j : Fin m) : ℕ)) hII'
            simp only at this
            rwa [Nat.mod_eq_of_lt (hlt I hI j), Nat.mod_eq_of_lt (hlt I' hI' j)] at this
          rw [← himg I hI, ← himg I' hI', heq]
        · intro I hI
          apply le_of_eq
          congr 2
          funext j
          exact (Nat.mod_eq_of_lt (hlt I hI j)).symm
        · intros
          exact mul_nonneg (Real.sqrt_nonneg _) (gapWeight_nonneg _ _ _ _)
    _ = Real.sqrt (Real.pi * m) * gapSum m k 0 := by rw [gapSum, mul_sum]

/-- The final comparison of constants, using `Γ(1/2) = √π` and `Γ((k+1)/2) ≤ 2 √(k!)`. -/
private lemma final_compare {m : ℕ} (hm : 0 < m) (k : ℕ) :
    Real.sqrt (Real.pi * m) * (4 ^ k * ((m - 0 : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2) /
        Real.sqrt (k.factorial : ℝ)) ≤
      4 ^ (k + 1) * (m : ℝ) ^ ((k : ℝ) / 2) * Real.Gamma (1 / 2) ^ (k + 1) /
        Real.Gamma (((k : ℝ) + 1) / 2) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Nat.sub_zero, Real.Gamma_one_half_eq, Real.sqrt_mul Real.pi_pos.le]
  have hsplit : (m : ℝ) ^ ((k : ℝ) / 2) = Real.sqrt m * (m : ℝ) ^ (((k : ℝ) - 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hmr]; congr 1; ring
  rw [hsplit]
  have hX : 0 ≤ Real.sqrt m * (m : ℝ) ^ (((k : ℝ) - 1) / 2) := by positivity
  have hP : 1 ≤ Real.sqrt Real.pi := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
  have hF : 0 < Real.sqrt (k.factorial : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos k)
  have hG : 0 < Real.Gamma (((k : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hGF := gamma_half_le k
  have hPk : Real.sqrt Real.pi ≤ Real.sqrt Real.pi ^ (k + 1) := by
    calc Real.sqrt Real.pi = Real.sqrt Real.pi ^ 1 := (pow_one _).symm
      _ ≤ Real.sqrt Real.pi ^ (k + 1) := pow_le_pow_right₀ hP (by omega)
  set X := Real.sqrt m * (m : ℝ) ^ (((k : ℝ) - 1) / 2) with hXdef
  set P := Real.sqrt Real.pi with hPdef
  set F := Real.sqrt (k.factorial : ℝ) with hFdef
  set G := Real.Gamma (((k : ℝ) + 1) / 2) with hGdef
  have hA : 0 ≤ (4 : ℝ) ^ k * X * F := by positivity
  calc P * Real.sqrt m * (4 ^ k * (m : ℝ) ^ (((k : ℝ) - 1) / 2) / F)
      = P * 4 ^ k * X / F := by rw [hXdef]; ring
    _ ≤ 4 ^ (k + 1) * X * P ^ (k + 1) / (2 * F) := by
        rw [div_le_div_iff₀ hF (by positivity)]
        calc P * 4 ^ k * X * (2 * F) = 2 * (P * (4 ^ k * X * F)) := by ring
          _ ≤ 4 * (P ^ (k + 1) * (4 ^ k * X * F)) := by
              nlinarith [mul_le_mul_of_nonneg_right hPk hA,
                mul_nonneg (zero_le_one.trans hP) hA]
          _ = 4 ^ (k + 1) * X * P ^ (k + 1) * F := by ring
    _ ≤ 4 ^ (k + 1) * X * P ^ (k + 1) / G :=
        div_le_div_of_nonneg_left (by positivity) hG hGF

/-! ### The collision bound -/

/-- The pair average over bridges of length `m` of `choose (L*, k)`, where `L*` counts the
interior times `1 ≤ i ≤ m - 1` at which the two bridges meet, is at most
`C^(k+1) m^(k/2) Γ(1/2)^(k+1) / Γ((k+1)/2)`, with one absolute constant `C`. -/
theorem expect_choose_collision_le :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m k : ℕ,
      (𝔼 e ∈ walkBridges m, 𝔼 f ∈ walkBridges m,
        (Nat.choose ((Finset.Icc 1 (m - 1)).filter
          (fun i => walkPosition e i = walkPosition f i)).card k : ℝ)) ≤
        C ^ (k + 1) * (m : ℝ) ^ ((k : ℝ) / 2) * Real.Gamma (1 / 2) ^ (k + 1) /
          Real.Gamma (((k : ℝ) + 1) / 2) := by
  refine ⟨4, by norm_num, fun m k => ?_⟩
  have hRHS : 0 ≤ (4 : ℝ) ^ (k + 1) * (m : ℝ) ^ ((k : ℝ) / 2) * Real.Gamma (1 / 2) ^ (k + 1) /
      Real.Gamma (((k : ℝ) + 1) / 2) := by
    positivity
  rcases Nat.even_or_odd m with hme | hmo
  · rcases Nat.lt_or_ge m 2 with hm | hm2
    · -- `m = 0`: one bridge, no interior time
      obtain rfl : m = 0 := by obtain ⟨r, hr⟩ := hme; omega
      have hne := walkBridges_nonempty hme
      have hempty : ∀ e f : Fin 0 → Bool,
          (Finset.Icc 1 (0 - 1)).filter (fun i => walkPosition e i = walkPosition f i) = ∅ :=
        fun _ _ => rfl
      simp only [hempty, card_empty]
      rw [expect_const hne, expect_const hne]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp only [Nat.choose_self, Nat.cast_one, Nat.cast_zero, zero_div, Real.rpow_zero,
          zero_add, pow_one, mul_one]
        rw [mul_div_assoc, div_self (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne']
        norm_num
      · rw [Nat.choose_eq_zero_of_lt hk, Nat.cast_zero]; positivity
    · calc _ ≤ Real.sqrt (Real.pi * m) * gapSum m k 0 := expect_choose_le_gapSum hm2 hme k
        _ ≤ Real.sqrt (Real.pi * m) * (4 ^ k * ((m - 0 : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2) /
            Real.sqrt (k.factorial : ℝ)) := by
          gcongr; exact gapSum_le m k 0 (by omega)
        _ ≤ _ := final_compare (by omega) k
  · -- odd `m`: no bridges
    have hB : walkBridges m = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      have h := (abs_walkPosition_le_and_even he le_rfl).2
      have h0 : walkPosition e m = 0 := (Finset.mem_filter.mp he).2
      rw [h0, add_zero] at h
      exact (Nat.not_even_iff_odd.mpr hmo) (by exact_mod_cast h)
    rw [hB, expect_empty]
    exact hRHS

end RandomWalk

end
