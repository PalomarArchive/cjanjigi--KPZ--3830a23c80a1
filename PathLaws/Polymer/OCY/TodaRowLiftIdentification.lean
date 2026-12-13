module

public import PathLaws.Polymer.OCY.TodaRowLiftPath

@[expose] public section

/-! # Identification of the finite-start Toda row path -/

open MeasureTheory Set
open scoped NNReal Topology

namespace PathLaws.Polymer.OCY

open RowLiftAux

private theorem scalar_unique (t : ℝ≥0) (X a p : C(Iic t, ℝ))
    (hX : ∀ u : Iic t, X u = a u - rowPrimitive t
      (⟨fun v => Real.exp (X v - p v), by fun_prop⟩ : C(Iic t, ℝ)) u) :
    X = rowScalar t a p := by
  -- Differentiate the exponential of the primitive on the real clamped extension.
  let f : ℝ → ℝ := fun r => Real.exp (X (rowClamp t r) - p (rowClamp t r))
  have hf : Continuous f := by dsimp only [f]; fun_prop
  let J : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..r, f s
  have hderiv (r : ℝ) (hr0 : 0 ≤ r) (hrt : r ≤ t) :
      HasDerivAt (fun r => Real.exp (J r))
        (Real.exp (a (rowClamp t r) - p (rowClamp t r))) r := by
    have hc : ((rowClamp t r).1 : ℝ) = r := by
      change ((min r.toNNReal t : ℝ≥0) : ℝ) = r
      rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hrt), Real.toNNReal_of_nonneg hr0]
      rfl
    have hx := hX (rowClamp t r)
    change X (rowClamp t r) = a (rowClamp t r) -
      ∫ s in (0 : ℝ)..((rowClamp t r).1 : ℝ), f s at hx
    rw [hc] at hx
    have he : Real.exp (J r) * f r =
        Real.exp (a (rowClamp t r) - p (rowClamp t r)) := by
      dsimp only [f]
      rw [← Real.exp_add, hx]
      congr 1
      dsimp only [J]
      ring
    rw [← he]
    exact (hf.integral_hasStrictDerivAt 0 r).hasDerivAt.exp
  -- Integrating that derivative fixes the positive factor at its initial value.
  have heq (u : Iic t) : Real.exp (J (u.1 : ℝ)) = rowFactor t a p u := by
    let g : ℝ → ℝ := fun r => Real.exp (a (rowClamp t r) - p (rowClamp t r))
    have hg : Continuous g := by dsimp only [g]; fun_prop
    have hi : IntervalIntegrable g volume 0 (u.1 : ℝ) := hg.intervalIntegrable 0 (u.1 : ℝ)
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr => hderiv r ((uIcc_of_le u.1.2) ▸ hr).1
        (((uIcc_of_le u.1.2) ▸ hr).2.trans (NNReal.coe_le_coe.mpr u.2))) hi
    have hz : J 0 = 0 := intervalIntegral.integral_same
    change Real.exp (J (u.1 : ℝ)) = 1 + ∫ r in (0 : ℝ)..(u.1 : ℝ), g r
    rw [hz, Real.exp_zero] at hh
    linarith
  -- Taking logarithms recovers exactly the scalar formula.
  apply ContinuousMap.ext
  intro u
  have hx := hX u
  change X u = a u - J (u.1 : ℝ) at hx
  change X u = a u - Real.log (rowFactor t a p u)
  rw [← heq u, Real.log_exp]
  exact hx

private theorem row_snoc_eval (m : ℕ) (t : ℝ≥0) (b : Fin m → C(Iic t, ℝ))
    (j : Fin (m + 1)) (u : Iic t) :
    (Fin.snoc (α := fun _ => C(Iic t, ℝ)) b 0 j) u =
      Fin.snoc (α := fun _ => ℝ) (fun i => b i u) 0 j := by
  -- Evaluate the final coordinate and every predecessor separately.
  cases j using Fin.lastCases with
  | last => simp only [Fin.snoc_last, ContinuousMap.zero_apply]
  | cast i => simp only [Fin.snoc_castSucc]

private theorem row_cons_eval (m : ℕ) (t : ℝ≥0) (b : Fin m → C(Iic t, ℝ))
    (j : Fin (m + 1)) (u : Iic t) :
    (Fin.cons (α := fun _ => C(Iic t, ℝ)) 0 b j) u =
      Fin.cons (α := fun _ => ℝ) 0 (fun i => b i u) j := by
  -- Evaluate the first coordinate and every successor separately.
  cases j using Fin.cases with
  | zero => simp only [Fin.cons_zero, ContinuousMap.zero_apply]
  | succ i => simp only [Fin.cons_succ]


/-- O'Connell, Section 8: the chosen finite-start row path agrees pointwise
with the explicit descending row construction on the entire compact prefix. -/
theorem chosen_toda_row_lift_eq (n : ℕ) (t : ℝ≥0) (x : TodaState (n + 1))
    (p : C(Iic t, EuclideanSpace ℝ (Fin (n + 1)))) (w : C(Iic t, ℝ))
    (u : Iic t) :
    Classical.choose (exists_toda_row_lift_path n) t x p w u =
      rowLift (n + 1) t x p w u := by
  let F := Classical.choose (exists_toda_row_lift_path n)
  let m := n + 1
  let d := rowDrive m t x p w
  let q := rowLower m t p
  let X : Fin (m + 1) → C(Iic t, ℝ) := fun j =>
    ⟨fun v => F t x p w v j, (continuous_apply j).comp (F t x p w).continuous⟩
  let b : Fin m → C(Iic t, ℝ) := fun i =>
    ⟨fun v => Real.exp (X i.succ v - q i v), by fun_prop⟩
  -- Rewrite each chosen integral equation using the certified occupation primitives.
  have heq (j : Fin (m + 1)) (v : Iic t) :
      X j v = d j v + rowPrimitive t (Fin.snoc (α := fun _ => C(Iic t, ℝ)) b 0 j) v -
        rowPrimitive t (Fin.cons (α := fun _ => C(Iic t, ℝ)) 0 b j) v := by
    have ho := rowPrimitive_occupation t (Fin.snoc (α := fun _ => C(Iic t, ℝ)) b 0 j) v
    have hi := rowPrimitive_occupation t (Fin.cons (α := fun _ => C(Iic t, ℝ)) 0 b j) v
    have h := (Classical.choose_spec (exists_toda_row_lift_path n)).2.2.2.1 t x p w v j
    dsimp only at h
    have hd : d j v = x j + Fin.snoc (α := fun _ => ℝ) (fun i => p v i - p ⟨0, t.2⟩ i)
        (w v - w ⟨0, t.2⟩) j := by
      cases j using Fin.lastCases with
      | last => simp only [d, rowDrive, Fin.snoc_last, ContinuousMap.add_apply,
          ContinuousMap.sub_apply, ContinuousMap.const_apply]; simp only [m, Fin.snoc_last]
      | cast i => simp only [d, rowDrive, Fin.snoc_castSucc, ContinuousMap.add_apply,
          ContinuousMap.sub_apply, ContinuousMap.const_apply, rowLower, ContinuousMap.coe_mk]
    rw [ho.2, hi.2, add_sub_assoc, ← integral_sub ho.1 hi.1, hd]
    convert h.2 using 1
    simp only [X, b, q, rowLower, ContinuousMap.coe_mk,
      row_snoc_eval, row_cons_eval, Pi.sub_apply, F]
    rfl
  -- Descend from the last coordinate, using scalar uniqueness at each positive index.
  have hrec (j : Fin (m + 1)) : X j = rowCorrection m t q j
      (d j + rowPrimitive t (Fin.snoc (α := fun _ => C(Iic t, ℝ)) b 0 j)) := by
    cases j using Fin.cases with
    | zero =>
      apply ContinuousMap.ext
      intro v
      have h := heq 0 v
      have hz : rowPrimitive t 0 v = 0 := intervalIntegral.integral_zero
      rw [Fin.cons_zero, hz, sub_zero] at h
      simpa only [rowCorrection, Fin.cases_zero, rowPrimitive,
        rowPrimitiveData, ContinuousMap.coe_mk, intervalIntegral.integral_zero,
        sub_zero, ContinuousMap.add_apply] using h
    | succ i =>
      apply scalar_unique t (X i.succ) _ (q i)
      intro v
      simpa only [Fin.cons_succ, ContinuousMap.add_apply] using heq i.succ v
  have hc (j : Fin (m + 1)) : X j = rowCoordinates m t d q j := by
    induction j using Fin.reverseInduction with
    | last =>
      rw [hrec, rowCoordinates, Fin.reverseInduction_last, Fin.snoc_last]
      have hz : rowPrimitive t 0 = 0 := by
        apply ContinuousMap.ext
        intro v
        exact intervalIntegral.integral_zero
      rw [hz, add_zero]
    | @cast i ih =>
      rw [hrec, rowCoordinates, Fin.reverseInduction_castSucc, Fin.snoc_castSucc]
      congr 2
      apply congrArg (rowPrimitive t)
      apply ContinuousMap.ext
      intro v
      change Real.exp (X i.succ v - q i v) = _
      rw [ih]
      rfl
  -- Evaluate the coordinate equality to identify the vector-valued paths.
  funext j
  exact congrArg (fun f : C(Iic t, ℝ) => f u) (hc j)

end PathLaws.Polymer.OCY
