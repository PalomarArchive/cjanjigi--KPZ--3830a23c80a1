module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import GreensCDRP.Analysis.RhoKCoefficient

/-!
# Run 057 item KN-G: exponential bound for the coefficient series

For `l ≥ 0` the series `S(l) = ∑ √a_k l^k` and its derivative series
`S₁(l) = ∑ (k+1) √a_(k+1) l^k` converge, and both sums are at most `C exp(C l⁴)` for one constant
`C`.

Origin: Run 053 (R1, kernel norms); intake audit K (Run 057), which added the summability
conjuncts and the calibration.
-/

@[expose] public section

namespace GreensCDRP

open scoped Nat

private lemma cf_add_two (k : ℕ) : rhoKNormCoefficient (k + 2) = rhoKNormCoefficient k / (2 * ((k : ℝ) + 1)) :=
  rhoK_norm_coefficient_add_two k

private lemma cf_nonneg (k : ℕ) : 0 ≤ rhoKNormCoefficient k := (rhoK_norm_coefficient_pos k).le

private lemma cf_zero : rhoKNormCoefficient 0 = 1 := rhoK_norm_coefficient_zero

private lemma cf_one_le : rhoKNormCoefficient 1 ≤ 1 := by
  have h1 : (((1 : ℕ) : ℝ) + 1) / 2 = 1 := by norm_num
  have hs : Real.sqrt Real.pi ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt Real.pi_le_four
  unfold rhoKNormCoefficient
  rw [h1, Real.Gamma_one, pow_one, mul_one, div_le_one (by norm_num)]
  exact hs

/-- `a_(2n), a_(2n+1) ≤ 1 / (2^n n!)`, from the two-step recurrence. -/
private lemma cf_le (n : ℕ) :
    rhoKNormCoefficient (2 * n) ≤ 1 / ((2 : ℝ) ^ n * n !) ∧ rhoKNormCoefficient (2 * n + 1) ≤ 1 / ((2 : ℝ) ^ n * n !) := by
  induction n with
  | zero =>
    simp only [mul_zero, zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
      div_one]
    exact ⟨cf_zero.le, cf_one_le⟩
  | succ n ih =>
    have hD : (0 : ℝ) < (2 : ℝ) ^ n * n ! := by positivity
    have hstep : ∀ j : ℕ, (n : ℝ) + 1 ≤ (j : ℝ) + 1 → rhoKNormCoefficient j ≤ 1 / ((2 : ℝ) ^ n * n !) →
        rhoKNormCoefficient (j + 2) ≤ 1 / ((2 : ℝ) ^ (n + 1) * (n + 1)!) := by
      intro j hj hcj
      rw [cf_add_two]
      have hpos : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
      calc rhoKNormCoefficient j / (2 * ((j : ℝ) + 1)) ≤ rhoKNormCoefficient j / (2 * ((n : ℝ) + 1)) :=
            div_le_div_of_nonneg_left (cf_nonneg j) hpos (by linarith)
        _ ≤ 1 / ((2 : ℝ) ^ n * n !) / (2 * ((n : ℝ) + 1)) :=
            div_le_div_of_nonneg_right hcj hpos.le
        _ = 1 / ((2 : ℝ) ^ (n + 1) * (n + 1)!) := by
            rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, div_div]
            push_cast
            ring
    refine ⟨?_, ?_⟩
    · rw [show 2 * (n + 1) = 2 * n + 2 by ring]
      exact hstep (2 * n) (by push_cast; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]) ih.1
    · rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring]
      exact hstep (2 * n + 1) (by push_cast; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]) ih.2

/-- Square-root form of the coefficient bound. -/
private lemma sqrt_le_of_cf_le {j n : ℕ} (h : rhoKNormCoefficient j ≤ 1 / ((2 : ℝ) ^ n * n !)) :
    Real.sqrt (rhoKNormCoefficient j) ≤ 1 / Real.sqrt ((2 : ℝ) ^ n * n !) := by
  calc Real.sqrt (rhoKNormCoefficient j) ≤ Real.sqrt (1 / ((2 : ℝ) ^ n * n !)) := Real.sqrt_le_sqrt h
    _ = 1 / Real.sqrt ((2 : ℝ) ^ n * n !) := by
        rw [Real.sqrt_div' _ (by positivity), Real.sqrt_one]

/-- The arithmetic–geometric comparison behind the growth bound. -/
private lemma key (c z w : ℝ) (hc : 0 ≤ c) (hz : 0 ≤ z) (n : ℕ)
    (hwn : w ≤ 1 / Real.sqrt ((2 : ℝ) ^ n * n !)) :
    c ^ n * w * z ^ (2 * n) ≤ ((c ^ 2 * z ^ 4) ^ n / n ! + (1 / 2 : ℝ) ^ n) / 2 := by
  have hD : (0 : ℝ) < (2 : ℝ) ^ n * n ! := by positivity
  have hX : 0 ≤ (c ^ 2 * z ^ 4) ^ n / (n ! : ℝ) := by positivity
  have hY : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
  have hcz : 0 ≤ c ^ n * z ^ (2 * n) := by positivity
  calc c ^ n * w * z ^ (2 * n) = (c ^ n * z ^ (2 * n)) * w := by ring
    _ ≤ (c ^ n * z ^ (2 * n)) * (1 / Real.sqrt ((2 : ℝ) ^ n * n !)) :=
        mul_le_mul_of_nonneg_left hwn hcz
    _ = Real.sqrt ((c ^ 2 * z ^ 4) ^ n / n ! * (1 / 2 : ℝ) ^ n) := by
        have hid : (c ^ 2 * z ^ 4) ^ n / (n ! : ℝ) * (1 / 2 : ℝ) ^ n =
            (c ^ n * z ^ (2 * n)) ^ 2 / ((2 : ℝ) ^ n * n !) := by
          rw [one_div_pow]
          field_simp
          ring
        rw [hid, Real.sqrt_div' _ hD.le, Real.sqrt_sq hcz]
        ring
    _ ≤ ((c ^ 2 * z ^ 4) ^ n / n ! + (1 / 2 : ℝ) ^ n) / 2 := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [sq_nonneg ((c ^ 2 * z ^ 4) ^ n / (n ! : ℝ) - (1 / 2 : ℝ) ^ n)]

/-- The comparison series. -/
private lemma summable_E (x : ℝ) :
    Summable (fun n : ℕ => (x ^ n / n ! + (1 / 2 : ℝ) ^ n) / 2) :=
  ((Real.summable_pow_div_factorial x).add summable_geometric_two).div_const 2

private lemma tsum_E_le (x : ℝ) (hx : 0 ≤ x) :
    ∑' n : ℕ, (x ^ n / n ! + (1 / 2 : ℝ) ^ n) / 2 ≤ (Real.exp x + 2) / 2 := by
  refine (summable_E x).tsum_le_of_sum_range_le fun n => ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  have h1 := Real.sum_le_exp_of_nonneg hx n
  have h2 := sum_geometric_two_le n
  linarith

private lemma one_add_le_two_exp (l : ℝ) : 1 + l ≤ 2 * Real.exp (l ^ 4) := by
  have h := Real.add_one_le_exp (l ^ 4)
  nlinarith [sq_nonneg (l ^ 2 - 1 / 2), sq_nonneg (l - 1 / 4)]

private lemma final_le (l u : ℝ) (hu : 0 ≤ u) :
    (1 + l) * (Real.exp u + 2) ≤ 6 * Real.exp (l ^ 4 + u) := by
  have h1 := one_add_le_two_exp l
  have h2 : Real.exp u + 2 ≤ 3 * Real.exp u := by
    have := Real.one_le_exp hu
    linarith
  have h3 : 0 ≤ Real.exp u + 2 := by positivity
  rw [Real.exp_add]
  nlinarith [Real.exp_pos (l ^ 4), Real.exp_pos u]

/-- The coefficient series `S(l) = ∑ √a_k l^k` and its derivative series
`S₁(l) = ∑ (k + 1) √a_(k+1) l^k`, with `a_k = √π / (2^k Γ((k+1)/2))`, converge at every
`l ≥ 0`, and both sums are at most `C exp(C l⁴)` for one constant `C` (`eq:rnchaos`). -/
theorem exists_rhoK_norm_series_exp_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℝ, 0 ≤ l →
      (Summable (fun k : ℕ => Real.sqrt (Real.sqrt Real.pi /
          ((2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2))) * l ^ k) ∧
        (∑' k : ℕ, Real.sqrt (Real.sqrt Real.pi /
          ((2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2))) * l ^ k) ≤
          C * Real.exp (C * l ^ 4)) ∧
      (Summable (fun k : ℕ => ((k : ℝ) + 1) * Real.sqrt (Real.sqrt Real.pi /
          ((2 : ℝ) ^ (k + 1) * Real.Gamma (((k : ℝ) + 2) / 2))) * l ^ k) ∧
        (∑' k : ℕ, ((k : ℝ) + 1) * Real.sqrt (Real.sqrt Real.pi /
          ((2 : ℝ) ^ (k + 1) * Real.Gamma (((k : ℝ) + 2) / 2))) * l ^ k) ≤
          C * Real.exp (C * l ^ 4)) := by
  refine ⟨6, by norm_num, fun l hl => ?_⟩
  have hexp : ∀ v : ℝ, v ≤ 6 * l ^ 4 → 6 * Real.exp v ≤ 6 * Real.exp (6 * l ^ 4) := by
    intro v hv
    have := Real.exp_le_exp.2 hv
    linarith
  have hl4 : 0 ≤ l ^ 4 := by positivity
  -- the first series
  set T : ℕ → ℝ := fun k => Real.sqrt (rhoKNormCoefficient k) * l ^ k with hT
  have hTnn : ∀ k, 0 ≤ T k := fun k => mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hl _)
  have hTe : ∀ n, T (2 * n) ≤ ((l ^ 4) ^ n / n ! + (1 / 2 : ℝ) ^ n) / 2 := by
    intro n
    have h := key 1 l (Real.sqrt (rhoKNormCoefficient (2 * n))) zero_le_one hl n (sqrt_le_of_cf_le (cf_le n).1)
    simpa only [one_pow, one_mul] using h
  have hTo : ∀ n, T (2 * n + 1) ≤
      l * (((l ^ 4) ^ n / n ! + (1 / 2 : ℝ) ^ n) / 2) := by
    intro n
    have h := key 1 l (Real.sqrt (rhoKNormCoefficient (2 * n + 1))) zero_le_one hl n
      (sqrt_le_of_cf_le (cf_le n).2)
    simp only [one_pow, one_mul] at h
    calc T (2 * n + 1) = l * (Real.sqrt (rhoKNormCoefficient (2 * n + 1)) * l ^ (2 * n)) := by
          simp only [hT, pow_succ]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h hl
  have hE1 := summable_E (l ^ 4)
  have hTe_s : Summable fun n => T (2 * n) :=
    hE1.of_nonneg_of_le (fun n => hTnn _) hTe
  have hTo_s : Summable fun n => T (2 * n + 1) :=
    (hE1.mul_left l).of_nonneg_of_le (fun n => hTnn _) hTo
  have hTs : Summable T := hTe_s.even_add_odd hTo_s
  have hTsum : ∑' k, T k ≤ 6 * Real.exp (6 * l ^ 4) := by
    rw [← tsum_even_add_odd hTe_s hTo_s]
    have h1 := hTe_s.tsum_le_tsum hTe hE1
    have h2 := hTo_s.tsum_le_tsum hTo (hE1.mul_left l)
    rw [tsum_mul_left] at h2
    have h3 := tsum_E_le (l ^ 4) hl4
    have h4 := final_le l (l ^ 4) hl4
    have h5 := hexp (l ^ 4 + l ^ 4) (by linarith)
    calc (∑' n, T (2 * n)) + ∑' n, T (2 * n + 1)
        ≤ (∑' n : ℕ, ((l ^ 4) ^ n / n ! + (1 / 2 : ℝ) ^ n) / 2) +
            l * ∑' n : ℕ, ((l ^ 4) ^ n / n ! + (1 / 2 : ℝ) ^ n) / 2 := add_le_add h1 h2
      _ = (1 + l) * ∑' n : ℕ, ((l ^ 4) ^ n / n ! + (1 / 2 : ℝ) ^ n) / 2 := by ring
      _ ≤ (1 + l) * ((Real.exp (l ^ 4) + 2) / 2) :=
          mul_le_mul_of_nonneg_left h3 (by linarith)
      _ = (1 + l) * (Real.exp (l ^ 4) + 2) / 2 := by ring
      _ ≤ 6 * Real.exp (l ^ 4 + l ^ 4) / 2 := by linarith
      _ ≤ 6 * Real.exp (6 * l ^ 4) := by
          have := Real.exp_pos (l ^ 4 + l ^ 4)
          linarith
  -- the second series
  set U : ℕ → ℝ := fun k => ((k : ℝ) + 1) * Real.sqrt (rhoKNormCoefficient (k + 1)) * l ^ k with hU
  have hUeq : (fun k : ℕ => ((k : ℝ) + 1) * Real.sqrt (Real.sqrt Real.pi /
      ((2 : ℝ) ^ (k + 1) * Real.Gamma (((k : ℝ) + 2) / 2))) * l ^ k) = U := by
    funext k
    simp only [hU, rhoKNormCoefficient]
    rw [show (((k + 1 : ℕ) : ℝ) + 1) / 2 = ((k : ℝ) + 2) / 2 by push_cast; ring]
  have hUnn : ∀ k, 0 ≤ U k := fun k =>
    mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (pow_nonneg hl _)
  have hpow : ∀ n : ℕ, (2 * (n : ℝ) + 2) ≤ 2 * 2 ^ n := by
    intro n
    have h := Nat.lt_two_pow_self (n := n)
    have h' : (n : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast h
    linarith
  have hUe : ∀ n, U (2 * n) ≤ 2 * (((2 ^ 2 * l ^ 4) ^ n / n ! + (1 / 2 : ℝ) ^ n) / 2) := by
    intro n
    have h := key 2 l (Real.sqrt (rhoKNormCoefficient (2 * n + 1))) zero_le_two hl n
      (sqrt_le_of_cf_le (cf_le n).2)
    have hw : 0 ≤ Real.sqrt (rhoKNormCoefficient (2 * n + 1)) * l ^ (2 * n) :=
      mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hl _)
    calc U (2 * n) = (2 * (n : ℝ) + 1) * (Real.sqrt (rhoKNormCoefficient (2 * n + 1)) * l ^ (2 * n)) := by
          simp only [hU]
          push_cast
          ring
      _ ≤ (2 * 2 ^ n) * (Real.sqrt (rhoKNormCoefficient (2 * n + 1)) * l ^ (2 * n)) :=
          mul_le_mul_of_nonneg_right (by linarith [hpow n]) hw
      _ = 2 * (2 ^ n * Real.sqrt (rhoKNormCoefficient (2 * n + 1)) * l ^ (2 * n)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h zero_le_two
  have hUo : ∀ n, U (2 * n + 1) ≤
      l * (2 * (((2 ^ 2 * l ^ 4) ^ n / n ! + (1 / 2 : ℝ) ^ n) / 2)) := by
    intro n
    have hc : rhoKNormCoefficient (2 * (n + 1)) ≤ 1 / ((2 : ℝ) ^ n * n !) := by
      refine (cf_le (n + 1)).1.trans ?_
      apply one_div_le_one_div_of_le (by positivity)
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      have h0 : (0 : ℝ) < (2 : ℝ) ^ n * n ! := by positivity
      have h1 : (1 : ℝ) ≤ 2 * ((n : ℝ) + 1) := by
        linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      push_cast
      nlinarith
    have h := key 2 l (Real.sqrt (rhoKNormCoefficient (2 * (n + 1)))) zero_le_two hl n (sqrt_le_of_cf_le hc)
    have hw : 0 ≤ Real.sqrt (rhoKNormCoefficient (2 * (n + 1))) * l ^ (2 * n) :=
      mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hl _)
    calc U (2 * n + 1) =
          l * ((2 * (n : ℝ) + 2) * (Real.sqrt (rhoKNormCoefficient (2 * (n + 1))) * l ^ (2 * n))) := by
          simp only [hU]
          rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, pow_succ]
          push_cast
          ring
      _ ≤ l * ((2 * 2 ^ n) * (Real.sqrt (rhoKNormCoefficient (2 * (n + 1))) * l ^ (2 * n))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hpow n) hw) hl
      _ = l * (2 * (2 ^ n * Real.sqrt (rhoKNormCoefficient (2 * (n + 1))) * l ^ (2 * n))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h zero_le_two) hl
  have hE2 := summable_E (2 ^ 2 * l ^ 4)
  have hUe_s : Summable fun n => U (2 * n) :=
    (hE2.mul_left 2).of_nonneg_of_le (fun n => hUnn _) hUe
  have hUo_s : Summable fun n => U (2 * n + 1) :=
    ((hE2.mul_left 2).mul_left l).of_nonneg_of_le (fun n => hUnn _) hUo
  have hUs : Summable U := hUe_s.even_add_odd hUo_s
  have hUsum : ∑' k, U k ≤ 6 * Real.exp (6 * l ^ 4) := by
    rw [← tsum_even_add_odd hUe_s hUo_s]
    have h1 := hUe_s.tsum_le_tsum hUe (hE2.mul_left 2)
    have h2 := hUo_s.tsum_le_tsum hUo ((hE2.mul_left 2).mul_left l)
    rw [tsum_mul_left, tsum_mul_left] at h2
    rw [tsum_mul_left] at h1
    have h3 := tsum_E_le (2 ^ 2 * l ^ 4) (by positivity)
    have h4 := final_le l (2 ^ 2 * l ^ 4) (by positivity)
    have h5 := hexp (l ^ 4 + 2 ^ 2 * l ^ 4) (by linarith)
    calc (∑' n, U (2 * n)) + ∑' n, U (2 * n + 1)
        ≤ 2 * (∑' n : ℕ, ((2 ^ 2 * l ^ 4) ^ n / n ! + (1 / 2 : ℝ) ^ n) / 2) +
            l * (2 * ∑' n : ℕ, ((2 ^ 2 * l ^ 4) ^ n / n ! + (1 / 2 : ℝ) ^ n) / 2) :=
          add_le_add h1 h2
      _ = 2 * ((1 + l) * ∑' n : ℕ, ((2 ^ 2 * l ^ 4) ^ n / n ! + (1 / 2 : ℝ) ^ n) / 2) := by
          ring
      _ ≤ 2 * ((1 + l) * ((Real.exp (2 ^ 2 * l ^ 4) + 2) / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by linarith)) zero_le_two
      _ = (1 + l) * (Real.exp (2 ^ 2 * l ^ 4) + 2) := by ring
      _ ≤ 6 * Real.exp (6 * l ^ 4) := h4.trans h5
  refine ⟨⟨hTs, hTsum⟩, ?_⟩
  rw [hUeq]
  exact ⟨hUs, hUsum⟩

end GreensCDRP

end
