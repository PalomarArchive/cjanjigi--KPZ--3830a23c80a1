module

public import PathLaws.Polymer.OCY.TodaKilledHarmonic

@[expose] public section

/-! # Exponential bounds for the zero-drift Toda row link

Source: O'Connell, §8.
-/

open MeasureTheory Set

namespace PathLaws.Polymer.OCY

-- The tangent line to the exponential at log c gives the adjustable slope.
private theorem exp_tangent (c z : ℝ) (hc : 0 < c) :
    c * z + c * (1 - Real.log c) ≤ Real.exp z := by
  -- Apply the tangent inequality at the logarithm of the slope.
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (z - Real.log c)) hc.le
  rw [Real.exp_sub, Real.exp_log hc, mul_div_cancel₀ _ hc.ne'] at h
  nlinarith only [h]

-- Each edge controls one sign of a lower-row coordinate.
private theorem row_edge_bound (n : ℕ) (x : TodaState (n + 1))
    (y : TodaState n) (i : Fin (n + 1)) :
    Real.exp (|y i| - ‖x‖) ≤
      Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i) := by
  -- The two upper-row coordinates are bounded by the sup norm.
  have hl : |x i.castSucc| ≤ ‖x‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i.castSucc
  have hr : |x i.succ| ≤ ‖x‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i.succ
  -- Select the edge that controls the sign of this coordinate.
  rcases le_total 0 (y i) with hy | hy
  · rw [abs_of_nonneg hy]
    have h := Real.exp_le_exp.mpr (show y i - ‖x‖ ≤ y i - x i.castSucc by
      have := le_abs_self (x i.castSucc); linarith)
    exact h.trans (le_add_of_nonneg_right (Real.exp_nonneg _))
  · rw [abs_of_nonpos hy]
    have h := Real.exp_le_exp.mpr (show -y i - ‖x‖ ≤ x i.succ - y i by
      have := neg_abs_le (x i.succ); linarith)
    exact h.trans (le_add_of_nonneg_left (Real.exp_nonneg _))

/-- An auxiliary bound for the literal zero-drift row-link fiber given in
O'Connell §8: the link has a product exponential-tail majorant, uniformly in
the upper row up to an exponential factor. -/
theorem toda_row_link_moment_le (n : ℕ) (b c : ℝ) (hb : 0 ≤ b) (hc : 0 < c)
    (x : TodaState (n + 1)) (y : TodaState n) :
    Real.exp (-(∑ i : Fin (n + 1),
      (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i)))) *
      Real.exp (b * ‖y‖) ≤
    Real.exp (c * (n + 1) * (‖x‖ + Real.log c - 1)) *
      ∏ i : Fin (n + 1), Real.exp (-(c - b) * |y i|) := by
  -- Sum the tangent estimate over all edges.
  have hedge (i : Fin (n + 1)) :
      c * (|y i| - ‖x‖) + c * (1 - Real.log c) ≤
        Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i) :=
    (exp_tangent c _ hc).trans (row_edge_bound n x y i)
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hedge i
  -- Bound the sup norm by the sum of the absolute coordinates.
  have hy : ‖y‖ ≤ ∑ i : Fin (n + 1), |y i| := by
    apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (y i))).2
    intro i
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (fun j _ => abs_nonneg (y j)) (Finset.mem_univ i)
  have hby := mul_le_mul_of_nonneg_left hy hb
  rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at hs ⊢
  nlinarith only [hs, hby]

/-- An auxiliary bound for the literal row-link fiber in O'Connell §8: its
product majorant is integrable by `integrable_exp_neg_mul_abs` whenever the
exponential decay rate is positive. -/
theorem toda_row_link_majorant_integrable (n : ℕ) (b c : ℝ) (h : b < c) :
    Integrable (fun y : TodaState n =>
      ∏ i : Fin (n + 1), Real.exp (-(c - b) * |y i|)) := by
  -- Integrate the one-dimensional tails against product Lebesgue measure.
  exact Integrable.fintype_prod fun _ => integrable_exp_neg_mul_abs _ (sub_pos.mpr h)

/-- An auxiliary bound for the literal zero-drift row-link fiber in O'Connell
§8: every nonnegative exponential moment of the unnormalized link is finite
and grows at most exponentially in the upper row. -/
theorem toda_row_link_exp_moment (n : ℕ) (b : ℝ) (hb : 0 ≤ b) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ x : TodaState (n + 1),
      Integrable (fun y : TodaState n =>
        Real.exp (-(∑ i : Fin (n + 1),
          (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i)))) *
          Real.exp (b * ‖y‖)) ∧
      (∫ y : TodaState n,
        Real.exp (-(∑ i : Fin (n + 1),
          (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i)))) *
          Real.exp (b * ‖y‖)) ≤ A * Real.exp (B * ‖x‖) := by
  -- Choose the decay and both upper-row constants before fixing x.
  let c := b + 1
  have hc : 0 < c := by dsimp [c]; linarith
  have hcb : 0 < c - b := by dsimp [c]; linarith
  let g : TodaState n → ℝ := fun y => ∏ i, Real.exp (-(c - b) * |y i|)
  -- The finite product of one-dimensional tails is integrable.
  have hg : Integrable g := toda_row_link_majorant_integrable n b c (sub_pos.mp hcb)
  let B : ℝ := c * (n + 1)
  let D : ℝ := Real.exp (B * (Real.log c - 1))
  refine ⟨D * ∫ y, g y, B, mul_nonneg (Real.exp_nonneg _) (integral_nonneg
    (fun y => Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)), ?_, ?_⟩
  · dsimp [B]; positivity
  intro x
  let K := Real.exp (c * (n + 1) * (‖x‖ + Real.log c - 1))
  have hbound (y : TodaState n) :
      Real.exp (-(∑ i : Fin (n + 1),
        (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i)))) *
        Real.exp (b * ‖y‖) ≤ K * g y :=
    toda_row_link_moment_le n b c hb hc x y
  have hf : Continuous (fun y : TodaState n =>
      Real.exp (-(∑ i : Fin (n + 1),
        (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i)))) *
        Real.exp (b * ‖y‖)) := by fun_prop
  -- Domination proves integrability and allows integration of the estimate.
  have hi := (hg.const_mul K).mono' hf.aestronglyMeasurable (ae_of_all _ fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
    exact hbound y)
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ y, K * g y := integral_mono hi (hg.const_mul K) hbound
    _ = K * ∫ y, g y := integral_const_mul _ _
    _ = D * (∫ y, g y) * Real.exp (B * ‖x‖) := by
      dsimp [K, D, B]
      rw [show c * (↑n + 1) * (‖x‖ + Real.log c - 1) =
        c * (↑n + 1) * (Real.log c - 1) + c * (↑n + 1) * ‖x‖ by ring,
        Real.exp_add]
      ring

/-- An auxiliary bound for the literal row-link fiber in O'Connell §8: the
lower-row Whittaker multiplier preserves integrability and the uniform
exponential upper-row bound for every nonnegative moment. The proof uses
`whittaker_values_exp_growth`, `exists_continuous_whittaker_values`, and
`existsUnique_whittaker_value`. -/
theorem toda_row_link_whittaker_exp_moment (n : ℕ) (b : ℝ) (hb : 0 ≤ b)
    (ψ : TodaState n → ℝ) (hψ : ∀ y, whittaker_value n y (ψ y)) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ x : TodaState (n + 1),
      Integrable (fun y : TodaState n =>
        Real.exp (-(∑ i : Fin (n + 1),
          (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i)))) *
          ψ y * Real.exp (b * ‖y‖)) ∧
      (∫ y : TodaState n,
        Real.exp (-(∑ i : Fin (n + 1),
          (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i)))) *
          ψ y * Real.exp (b * ‖y‖)) ≤ A * Real.exp (B * ‖x‖) := by
  -- The Whittaker growth factor costs one unit of exponential moment.
  obtain ⟨C, hC, hgrowth⟩ := whittaker_values_exp_growth n
  obtain ⟨A, B, hA, hB, hmoment⟩ := toda_row_link_exp_moment n (b + 1) (by linarith)
  -- Fix the constants independently of the upper row.
  refine ⟨C * A, B, mul_nonneg hC hA, hB, ?_⟩
  intro x
  let f : TodaState n → ℝ := fun y =>
    Real.exp (-(∑ i : Fin (n + 1),
      (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i)))) *
      Real.exp ((b + 1) * ‖y‖)
  let g : TodaState n → ℝ := fun y =>
    Real.exp (-(∑ i : Fin (n + 1),
      (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i)))) *
      ψ y * Real.exp (b * ‖y‖)
  have hf : Integrable f := (hmoment x).1
  -- Uniqueness transfers continuity from the accepted continuous values to ψ.
  obtain ⟨φ, hφ, hφcont⟩ := exists_continuous_whittaker_values n
  have heq : ψ = φ := funext fun y => (existsUnique_whittaker_value n y).unique (hψ y) (hφ y)
  have hcont : Continuous g := by
    dsimp only [g]
    rw [heq]
    fun_prop
  -- Compare the norm with the integrable moment majorant.
  have hbound (y : TodaState n) : ‖g y‖ ≤ C * f y := by
    dsimp only [g, f]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.exp_pos _)]
    have h := (hgrowth ψ hψ y).1
    calc
      _ ≤ Real.exp (-(∑ i : Fin (n + 1),
          (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i)))) *
          (C * Real.exp ‖y‖) * Real.exp (b * ‖y‖) := by gcongr
      _ = _ := by rw [show (b + 1) * ‖y‖ = ‖y‖ + b * ‖y‖ by ring,
        Real.exp_add]; ring
  have hg : Integrable g := (hf.const_mul C).mono' hcont.aestronglyMeasurable
    (ae_of_all _ hbound)
  -- Integrate the comparison and use the unweighted moment bound.
  refine ⟨hg, ?_⟩
  calc
    ∫ y, g y ≤ ∫ y, C * f y := integral_mono hg (hf.const_mul C)
      (fun y => (le_abs_self (g y)).trans (by simpa only [Real.norm_eq_abs] using hbound y))
    _ = C * ∫ y, f y := integral_const_mul _ _
    _ ≤ C * (A * Real.exp (B * ‖x‖)) := mul_le_mul_of_nonneg_left (hmoment x).2 hC
    _ = _ := by ring

end PathLaws.Polymer.OCY
