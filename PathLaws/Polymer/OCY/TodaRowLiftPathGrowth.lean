module

public import PathLaws.Polymer.OCY.TodaRowLiftPositiveFactors
public import PathLaws.Polymer.OCY.TodaRowLiftIdentification
public import PathLaws.Brownian.MaximalTail

@[expose] public section

/-! # Growth of the finite-start Toda row -/

open MeasureTheory Set
open scoped NNReal Topology

namespace PathLaws.Polymer.OCY

open RowLiftAux

/-- O'Connell, Section 8 and `rowPositiveFactors_cast`: the positive factors
are bounded uniformly on a finite horizon by a rank-dependent power. -/
theorem rowPositiveFactors_le (m : ℕ) (t : ℝ≥0)
    (d : Fin (m + 1) → C(Iic t, ℝ)) (p : Fin m → C(Iic t, ℝ))
    (D L : ℝ) (hD : ∀ j u, |d j u| ≤ D) (hL : ∀ i u, |p i u| ≤ L)
    (j : Fin (m + 1)) (u : Iic t) :
    rowPositiveFactors m t d p j u ≤ (1 + (t : ℝ) * Real.exp (D + L)) ^ (m - j.val) := by
  let A : ℝ := 1 + (t : ℝ) * Real.exp (D + L)
  have hA : 1 ≤ A := by dsimp [A]; exact le_add_of_nonneg_right (mul_nonneg t.2 (Real.exp_pos _).le)
  -- Descend through the factor recurrence from the terminal factor.
  induction j using Fin.reverseInduction generalizing u with
  | last => simp only [rowPositiveFactors_last, ContinuousMap.one_apply, Fin.val_last, Nat.sub_self, pow_zero, le_refl]
  | @cast i ih =>
    let f : C(Iic t, ℝ) := ⟨fun v => Real.exp (d i.succ v - p i v) *
      rowPositiveFactors m t d p i.succ v, by fun_prop⟩
    have hf := rowPrimitive_occupation t f u
    have hbound (v : Iic t) : f v ≤ Real.exp (D + L) * A ^ (m - i.succ.val) := by
      have hd := (abs_le.mp (hD i.succ v)).2
      have hp := (abs_le.mp (hL i v)).1
      have he : Real.exp (d i.succ v - p i v) ≤ Real.exp (D + L) :=
        Real.exp_le_exp.mpr (by linarith)
      exact mul_le_mul he (ih v) (le_trans zero_le_one (one_le_rowPositiveFactors _ _ _ _ _ _))
        (Real.exp_pos _).le
    -- Integrate the pointwise envelope over the actual elapsed prefix.
    have hi : rowPrimitive t f u ≤ (u.1 : ℝ) * (Real.exp (D + L) * A ^ (m - i.succ.val)) := by
      rw [hf.2]
      calc
        _ ≤ ∫ _ : Iic u.1, Real.exp (D + L) * A ^ (m - i.succ.val) ∂occupationTimeMeasure u.1 :=
          integral_mono hf.1 (integrable_const _) (fun v => hbound ⟨v.1, v.2.trans u.2⟩)
        _ = _ := by rw [integral_const, FeynmanKacRegularityAux.occupationTimeMeasure_real_univ, smul_eq_mul]
    -- The extra one is absorbed by the successor power.
    have hpow : 1 ≤ A ^ (m - i.succ.val) := one_le_pow₀ hA
    have ht : (u.1 : ℝ) ≤ t := NNReal.coe_le_coe.mpr u.2
    have hk : m - i.castSucc.val = (m - i.succ.val) + 1 := by simp only [Fin.val_castSucc, Fin.val_succ]; omega
    rw [rowPositiveFactors_cast]
    change 1 + rowPrimitive t f u ≤ A ^ (m - i.castSucc.val)
    rw [hk, pow_succ]
    dsimp only [A] at *
    have hn : 0 ≤ Real.exp (D + L) * (1 + (t : ℝ) * Real.exp (D + L)) ^ (m - i.succ.val) := by positivity
    nlinarith

/-- O'Connell, Section 8 and `rowPositiveFactors_le`: logarithms of the
positive factors are nonnegative and grow at most linearly in rank. -/
theorem rowPositiveFactors_log_bounds (m : ℕ) (t : ℝ≥0)
    (d : Fin (m + 1) → C(Iic t, ℝ)) (p : Fin m → C(Iic t, ℝ))
    (D L : ℝ) (hD : ∀ j u, |d j u| ≤ D) (hL : ∀ i u, |p i u| ≤ L)
    (j : Fin (m + 1)) (u : Iic t) :
    0 ≤ Real.log (rowPositiveFactors m t d p j u) ∧
      Real.log (rowPositiveFactors m t d p j u) ≤
        (m - j.val : ℕ) * Real.log (1 + (t : ℝ) * Real.exp (D + L)) := by
  -- Monotonicity of the logarithm transfers both bounds on the positive factor.
  have hpos := one_le_rowPositiveFactors m t d p j u
  have hupper := rowPositiveFactors_le m t d p D L hD hL j u
  refine ⟨Real.log_nonneg hpos, ?_⟩
  have h := Real.log_le_log (lt_of_lt_of_le zero_lt_one hpos) hupper
  simpa only [Real.log_pow] using h

/-- O'Connell, Section 8 and the factor coordinate formulas: each row
coordinate is bounded by its driver and two logarithmic factor bounds. -/
theorem rowCoordinates_abs_le (m : ℕ) (t : ℝ≥0)
    (d : Fin (m + 1) → C(Iic t, ℝ)) (p : Fin m → C(Iic t, ℝ))
    (D L : ℝ) (hD : ∀ j u, |d j u| ≤ D) (hL : ∀ i u, |p i u| ≤ L)
    (j : Fin (m + 1)) (u : Iic t) :
    |rowCoordinates m t d p j u| ≤
      D + 2 * m * Real.log (1 + (t : ℝ) * Real.exp (D + L)) := by
  let B := Real.log (1 + (t : ℝ) * Real.exp (D + L))
  have hB : 0 ≤ B := Real.log_nonneg (le_add_of_nonneg_right
    (mul_nonneg t.2 (Real.exp_pos _).le))
  have hb (k : Fin (m + 1)) :
      0 ≤ Real.log (rowPositiveFactors m t d p k u) ∧
      Real.log (rowPositiveFactors m t d p k u) ≤ (m : ℝ) * B := by
    have h := rowPositiveFactors_log_bounds m t d p D L hD hL k u
    refine ⟨h.1, h.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m k.val) hB
  -- Apply the first-coordinate and successor identities separately.
  cases j using Fin.cases with
  | zero =>
    rw [rowCoordinates_zero_factor]
    have hd := abs_le.mp (hD 0 u)
    have hf := hb 0
    apply abs_le.mpr
    constructor <;> nlinarith
  | succ i =>
    rw [rowCoordinates_succ_factor]
    have hd := abs_le.mp (hD i.succ u)
    have hf := hb i.succ
    have hg := hb i.castSucc
    apply abs_le.mpr
    constructor <;> nlinarith

/-- The elementary logarithmic bound used in O'Connell, Section 8. -/
theorem log_one_add_mul_exp_le (T A : ℝ) (hT : 0 ≤ T) (hA : 0 ≤ A) :
    Real.log (1 + T * Real.exp A) ≤ Real.log (1 + T) + A := by
  -- Compare with the product before applying the increasing logarithm.
  have he : 1 ≤ Real.exp A := Real.one_le_exp hA
  have hp : 0 < 1 + T * Real.exp A := by positivity
  have hprod : 1 + T * Real.exp A ≤ (1 + T) * Real.exp A := by nlinarith
  have h := Real.log_le_log hp hprod
  rw [Real.log_mul (by positivity : (1 + T) ≠ 0) (Real.exp_ne_zero _), Real.log_exp] at h
  exact h

/-- O'Connell, Section 8 and `rowCoordinates_abs_le`: the coordinate growth is
linear in the driver and lower-row bounds and in the logarithm of the horizon. -/
theorem rowCoordinates_abs_le_linear (m : ℕ) (t : ℝ≥0)
    (d : Fin (m + 1) → C(Iic t, ℝ)) (p : Fin m → C(Iic t, ℝ))
    (D L : ℝ) (hL0 : 0 ≤ L) (hD : ∀ j u, |d j u| ≤ D)
    (hL : ∀ i u, |p i u| ≤ L) (j : Fin (m + 1)) (u : Iic t) :
    |rowCoordinates m t d p j u| ≤
      D + 2 * m * (Real.log (1 + (t : ℝ)) + D + L) := by
  -- The driver bound is nonnegative even at rank zero and zero horizon.
  have hD0 : 0 ≤ D := (abs_nonneg (d 0 ⟨0, t.2⟩)).trans (hD 0 ⟨0, t.2⟩)
  have hlog := log_one_add_mul_exp_le (t : ℝ) (D + L) t.2 (add_nonneg hD0 hL0)
  have hcoord := rowCoordinates_abs_le m t d p D L hD hL j u
  have hm : (0 : ℝ) ≤ 2 * m := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hlog hm]

/-- O'Connell, Section 8, `chosen_toda_row_lift_eq`, and the translated inputs
of `exists_toda_row_link_two_c12_moving_forward_identities`: on one fixed
horizon every coordinate has a linear bound in the initial rows and maxima. -/
theorem chosen_toda_row_lift_translated_growth (n : ℕ) (T : ℝ≥0)
    (x : TodaState (n + 1)) (y : TodaState n)
    (v : Fin (n + 1) → C(ℝ≥0, ℝ)) (w : C(ℝ≥0, ℝ)) :
    let p : C(Iic T, EuclideanSpace ℝ (Fin (n + 1))) :=
      ⟨fun u => WithLp.toLp 2 (fun i => y i + v i (0 + u.1)),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩
    let M := (∑ i, pathAbsMax T (v i)) + pathAbsMax T w
    ∀ (u : Iic T) (j : Fin (n + 2)),
      |Classical.choose (exists_toda_row_lift_path n) T x p (scalarArc 0 T w) u j| ≤
        (6 * (n + 1) + 3 : ℝ) *
          (‖x‖ + ‖y‖ + M + Real.log (1 + (T : ℝ))) := by
  classical
  intro p M u j
  -- The full-horizon maxima dominate each input at every prefix time, including zero.
  have hv (i : Fin (n + 1)) (s : ℝ≥0) (hs : s ≤ T) : |v i s| ≤ pathAbsMax T (v i) :=
    (pathAbsMax_le_iff_provider T (v i) _).1 le_rfl s hs
  have hw (s : ℝ≥0) (hs : s ≤ T) : |w s| ≤ pathAbsMax T w :=
    (pathAbsMax_le_iff_provider T w _).1 le_rfl s hs
  have hv0 (i : Fin (n + 1)) : 0 ≤ pathAbsMax T (v i) :=
    (abs_nonneg _).trans (hv i 0 bot_le)
  have hw0 : 0 ≤ pathAbsMax T w := (abs_nonneg _).trans (hw 0 bot_le)
  have hsum : 0 ≤ ∑ i, pathAbsMax T (v i) := Finset.sum_nonneg fun i _ => hv0 i
  have hM : 0 ≤ M := add_nonneg hsum hw0
  have hvi (i : Fin (n + 1)) : pathAbsMax T (v i) ≤ M := by
    have h := Finset.single_le_sum (fun k _ => hv0 k) (Finset.mem_univ i)
    dsimp only [M]
    linarith
  have hwM : pathAbsMax T w ≤ M := by dsimp only [M]; linarith
  -- The lower path and normalized free drivers have the required uniform bounds.
  let D := ‖x‖ + 2 * M
  let L := ‖y‖ + M
  have hL0 : 0 ≤ L := add_nonneg (norm_nonneg _) hM
  have hlow (i : Fin (n + 1)) (s : Iic T) :
      |rowLower (n + 1) T p i s| ≤ L := by
    have hy : |y i| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y i
    have hi := (hv i s.1 s.2).trans (hvi i)
    change |y i + v i (0 + s.1)| ≤ L
    simp only [zero_add]
    exact (abs_add_le _ _).trans (add_le_add hy hi)
  have hdrive (k : Fin (n + 2)) (s : Iic T) :
      |rowDrive (n + 1) T x p (scalarArc 0 T w) k s| ≤ D := by
    have hx : |x k| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x k
    cases k using Fin.lastCases with
    | last =>
      have hws := (hw s.1 s.2).trans hwM
      have hwz := (hw 0 bot_le).trans hwM
      simp only [rowDrive, Fin.snoc_last, ContinuousMap.add_apply, ContinuousMap.sub_apply,
        ContinuousMap.const_apply, scalarArc, ContinuousMap.coe_mk, zero_add, sub_self, sub_zero]
      have hh : |w s.1 - w 0| ≤ |w s.1| + |w 0| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (w s.1) (-w 0)
      have ha := abs_add_le (x (Fin.last (n + 1))) (w s.1 - w 0)
      dsimp only [D]
      linarith
    | cast i =>
      have hvs := (hv i s.1 s.2).trans (hvi i)
      have hvz := (hv i 0 bot_le).trans (hvi i)
      simp only [rowDrive, Fin.snoc_castSucc, ContinuousMap.add_apply, ContinuousMap.sub_apply,
        ContinuousMap.const_apply, rowLower, ContinuousMap.coe_mk]
      change |x i.castSucc + ((y i + v i (0 + s.1)) - (y i + v i (0 + 0)))| ≤ D
      simp only [zero_add]
      have hh : |v i s.1 - v i 0| ≤ |v i s.1| + |v i 0| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (v i s.1) (-v i 0)
      have ha := abs_add_le (x i.castSucc) (v i s.1 - v i 0)
      have he : y i + v i s.1 - (y i + v i 0) = v i s.1 - v i 0 := by ring
      rw [he]
      dsimp only [D]
      linarith
  -- Identify the chosen path with the explicit row and simplify the rank constant.
  have hc := rowCoordinates_abs_le_linear (n + 1) T
    (rowDrive (n + 1) T x p (scalarArc 0 T w)) (rowLower (n + 1) T p)
    D L hL0 hdrive hlow j u
  have hlog : 0 ≤ Real.log (1 + (T : ℝ)) := Real.log_nonneg (by linarith [T.2])
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg _
  have hy0 : 0 ≤ ‖y‖ := norm_nonneg _
  rw [chosen_toda_row_lift_eq]
  change |rowCoordinates (n + 1) T (rowDrive (n + 1) T x p (scalarArc 0 T w))
    (rowLower (n + 1) T p) j u| ≤ _
  dsimp only [D, L] at hc
  push_cast at *
  nlinarith

/-- O'Connell, Section 8 and `chosen_toda_row_lift_translated_growth`: the
endpoint exponential is dominated by an exponential of the input maxima. -/
theorem chosen_toda_row_lift_translated_exp_bound (n : ℕ) (T : ℝ≥0)
    (x : TodaState (n + 1)) (y : TodaState n)
    (v : Fin (n + 1) → C(ℝ≥0, ℝ)) (w : C(ℝ≥0, ℝ)) (a : ℝ) (ha : 0 ≤ a) :
    let p : C(Iic T, EuclideanSpace ℝ (Fin (n + 1))) :=
      ⟨fun u => WithLp.toLp 2 (fun i => y i + v i (0 + u.1)),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩
    let M := (∑ i, pathAbsMax T (v i)) + pathAbsMax T w
    ∀ j : Fin (n + 2),
      Real.exp (a * |Classical.choose (exists_toda_row_lift_path n) T x p
        (scalarArc 0 T w) ⟨T, le_rfl⟩ j|) ≤
      Real.exp (a * ((6 * (n + 1) + 3 : ℝ) *
        (‖x‖ + ‖y‖ + M + Real.log (1 + (T : ℝ))))) := by
  -- Monotonicity turns the endpoint growth estimate into an exponential bound.
  intro p M j
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left
    (chosen_toda_row_lift_translated_growth n T x y v w ⟨T, le_rfl⟩ j) ha

/-- O'Connell, Section 8 and `rowPositiveFactors_le`: a common larger horizon
bounds all elapsed prefixes, while retaining the lower bound by one. -/
theorem rowPositiveFactors_bounds_horizon (m : ℕ) (t T : ℝ≥0) (ht : t ≤ T)
    (d : Fin (m + 1) → C(Iic t, ℝ)) (p : Fin m → C(Iic t, ℝ))
    (D L : ℝ) (hD : ∀ j u, |d j u| ≤ D) (hL : ∀ i u, |p i u| ≤ L)
    (j : Fin (m + 1)) (u : Iic t) :
    1 ≤ rowPositiveFactors m t d p j u ∧
    rowPositiveFactors m t d p j u ≤ (1 + (T : ℝ) * Real.exp (D + L)) ^ (m - j.val) := by
  -- Increase the horizon in the factor estimate, preserving the exponent.
  refine ⟨one_le_rowPositiveFactors m t d p j u, (rowPositiveFactors_le m t d p D L hD hL j u).trans ?_⟩
  apply pow_le_pow_left₀ (by positivity)
  simpa only [add_comm] using add_le_add_left (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr ht)
    (Real.exp_pos _).le) 1

end PathLaws.Polymer.OCY
