module

public import PathLaws.Polymer.OCY.TodaRowLiftPath

@[expose] public section

/-! # Positive factors for the finite-start Toda row -/

open MeasureTheory Set
open scoped NNReal Topology

namespace PathLaws.Polymer.OCY

open RowLiftAux

/-- O'Connell, Section 8: the positive factors of the descending row construction. -/
noncomputable def rowPositiveFactors (m : ℕ) (t : ℝ≥0)
    (d : Fin (m + 1) → C(Iic t, ℝ)) (p : Fin m → C(Iic t, ℝ)) :
    Fin (m + 1) → C(Iic t, ℝ) :=
  Fin.reverseInduction (ContinuousMap.const _ 1) (fun i next =>
    ContinuousMap.const _ 1 + rowPrimitive t
      ⟨fun u => Real.exp (d i.succ u - p i u) * next u, by fun_prop⟩)

/-- O'Connell, Section 8 and rowCoordinates: the last factor is one, including rank zero. -/
theorem rowPositiveFactors_last (m : ℕ) (t : ℝ≥0)
    (d : Fin (m + 1) → C(Iic t, ℝ)) (p : Fin m → C(Iic t, ℝ)) :
    rowPositiveFactors m t d p (Fin.last m) = 1 := by
  rw [rowPositiveFactors, Fin.reverseInduction_last]
  rfl

/-- O'Connell, Section 8 and rowPrimitive: each factor is one plus its outgoing primitive. -/
theorem rowPositiveFactors_cast (m : ℕ) (t : ℝ≥0)
    (d : Fin (m + 1) → C(Iic t, ℝ)) (p : Fin m → C(Iic t, ℝ)) (i : Fin m) :
    rowPositiveFactors m t d p i.castSucc = 1 + rowPrimitive t
      ⟨fun u => Real.exp (d i.succ u - p i u) * rowPositiveFactors m t d p i.succ u,
        by fun_prop⟩ := by
  rw [rowPositiveFactors, Fin.reverseInduction_castSucc]
  rfl

/-- O'Connell, Section 8 and rowPrimitive_occupation: every factor is at least one. -/
theorem one_le_rowPositiveFactors (m : ℕ) (t : ℝ≥0)
    (d : Fin (m + 1) → C(Iic t, ℝ)) (p : Fin m → C(Iic t, ℝ))
    (j : Fin (m + 1)) (u : Iic t) : 1 ≤ rowPositiveFactors m t d p j u := by
  induction j using Fin.reverseInduction generalizing u with
  | last => simp only [rowPositiveFactors_last, ContinuousMap.one_apply, le_refl]
  | @cast i ih =>
    -- The integrand is nonnegative on every elapsed prefix.
    rw [rowPositiveFactors_cast]
    change 1 ≤ 1 + rowPrimitive t _ u
    rw [(rowPrimitive_occupation t _ u).2]
    apply le_add_of_nonneg_right
    apply integral_nonneg
    intro v
    exact mul_nonneg (Real.exp_pos _).le (le_trans zero_le_one (ih _))

/-- O'Connell, Section 8 and rowPrimitive_zero: factors start at one, including zero horizon. -/
theorem rowPositiveFactors_zero (m : ℕ) (t : ℝ≥0)
    (d : Fin (m + 1) → C(Iic t, ℝ)) (p : Fin m → C(Iic t, ℝ))
    (j : Fin (m + 1)) : rowPositiveFactors m t d p j ⟨0, t.2⟩ = 1 := by
  -- Separate the terminal coordinate from a coordinate with a successor.
  cases j using Fin.lastCases with
  | last => simp only [rowPositiveFactors_last, ContinuousMap.one_apply]
  | cast i =>
    rw [rowPositiveFactors_cast]
    change 1 + rowPrimitive t _ _ = 1
    rw [rowPrimitive_zero, add_zero]

private theorem scalar_primitive_log (t : ℝ≥0) (a p : C(Iic t, ℝ)) (u : Iic t) :
    rowPrimitive t ⟨fun v => Real.exp (rowScalar t a p v - p v), by fun_prop⟩ u =
      Real.log (rowFactor t a p u) := by
  -- Compare the scalar integral equation with its logarithmic definition.
  have h := (rowScalar_integral t a p u).2
  have hp := (rowPrimitive_occupation t ⟨fun v => Real.exp (rowScalar t a p v - p v), by fun_prop⟩ u).2
  change rowPrimitive t _ u = (∫ v : Iic u.1, Real.exp (rowScalar t a p ⟨v.1, v.2.trans u.2⟩ - p ⟨v.1, v.2.trans u.2⟩) ∂occupationTimeMeasure u.1) at hp
  rw [← hp] at h
  change a u - Real.log (rowFactor t a p u) = _ at h
  linarith

/-- O'Connell, Section 8 and rowScalar_integral: the actual outgoing primitive is
 the logarithm of its predecessor factor. -/
theorem rowCoordinates_outgoing_primitive (m : ℕ) (t : ℝ≥0)
    (d : Fin (m + 1) → C(Iic t, ℝ)) (p : Fin m → C(Iic t, ℝ))
    (i : Fin m) (u : Iic t) :
    rowPrimitive t ⟨fun v => Real.exp (rowCoordinates m t d p i.succ v - p i v),
      by fun_prop⟩ u = Real.log (rowPositiveFactors m t d p i.castSucc u) := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
   induction i using Fin.reverseInduction generalizing u with
   | last =>
    -- The successor is the last coordinate, with no outgoing primitive.
    have hx : rowCoordinates (m + 1) t d p (Fin.last m).succ =
        rowScalar t (d (Fin.last m).succ) (p (Fin.last m)) := by
      rw [Fin.succ_last, rowCoordinates, Fin.reverseInduction_last]
      rfl
    simp only [hx, scalar_primitive_log, rowPositiveFactors_cast]
    congr 1
    simp only [rowFactor, ContinuousMap.add_apply, ContinuousMap.const_apply, ContinuousMap.one_apply]
    congr 1
    apply congrArg (fun f : C(Iic t, ℝ) => rowPrimitive t f u)
    apply ContinuousMap.ext
    intro v
    simp only [Fin.succ_last, rowPositiveFactors_last, ContinuousMap.coe_mk, ContinuousMap.one_apply, mul_one]
   | @cast i ih =>
    -- The successor's outgoing primitive is the logarithm of the next factor.
    let b : C(Iic t, ℝ) := ⟨fun v => Real.exp (rowCoordinates (m + 1) t d p i.succ.succ v - p i.succ v), by fun_prop⟩
    let a := d i.castSucc.succ + rowPrimitive t b
    have hx : rowCoordinates (m + 1) t d p i.castSucc.succ = rowScalar t a (p i.castSucc) := by
      rw [Fin.succ_castSucc, rowCoordinates, Fin.reverseInduction_castSucc]
      rfl
    simp only [hx, scalar_primitive_log, rowPositiveFactors_cast]
    congr 1
    simp only [rowFactor, ContinuousMap.add_apply, ContinuousMap.const_apply, ContinuousMap.one_apply]
    congr 1
    apply congrArg (fun f : C(Iic t, ℝ) => rowPrimitive t f u)
    apply ContinuousMap.ext
    intro v
    change Real.exp (a v - p i.castSucc v) = _
    have hp : 0 < rowPositiveFactors (m + 1) t d p i.castSucc.succ v :=
      lt_of_lt_of_le zero_lt_one (one_le_rowPositiveFactors _ _ _ _ _ _)
    have hv := ih v
    rw [Fin.succ_castSucc] at hp
    change rowPrimitive t b v = _ at hv
    change Real.exp ((d i.castSucc.succ v + rowPrimitive t b v) - p i.castSucc v) = _
    rw [hv, show d i.castSucc.succ v + Real.log _ - p i.castSucc v =
      (d i.castSucc.succ v - p i.castSucc v) + Real.log _ by ring,
      Real.exp_add, Real.exp_log hp]
    rfl

private theorem coordinates_recurrence (m : ℕ) (t : ℝ≥0)
    (d : Fin (m + 1) → C(Iic t, ℝ)) (p : Fin m → C(Iic t, ℝ))
    (j : Fin (m + 1)) :
    rowCoordinates m t d p j = rowCorrection m t p j
      (d j + rowPrimitive t (Fin.snoc (α := fun _ => C(Iic t, ℝ))
        (fun i => ⟨fun v => Real.exp (rowCoordinates m t d p i.succ v - p i v),
          by fun_prop⟩) 0 j)) := by
  -- Separate the terminal coordinate from a coordinate with a successor.
  cases j using Fin.lastCases with
  | last =>
    have hz : rowPrimitive t 0 = 0 := by
      apply ContinuousMap.ext
      intro u
      exact intervalIntegral.integral_zero
    simp only [rowCoordinates, Fin.reverseInduction_last, Fin.snoc_last, hz, add_zero]
  | cast i =>
    rw [Fin.snoc_castSucc, rowCoordinates, Fin.reverseInduction_castSucc]
    rfl

private theorem outgoing_log (m : ℕ) (t : ℝ≥0)
    (d : Fin (m + 1) → C(Iic t, ℝ)) (p : Fin m → C(Iic t, ℝ))
    (j : Fin (m + 1)) (u : Iic t) :
    rowPrimitive t (Fin.snoc (α := fun _ => C(Iic t, ℝ))
      (fun i => ⟨fun v => Real.exp (rowCoordinates m t d p i.succ v - p i v),
        by fun_prop⟩) 0 j) u = Real.log (rowPositiveFactors m t d p j u) := by
  -- Separate the terminal coordinate from a coordinate with a successor.
  cases j using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last, rowPositiveFactors_last, ContinuousMap.one_apply, Real.log_one]
    exact intervalIntegral.integral_zero
  | cast i =>
    rw [Fin.snoc_castSucc]
    exact rowCoordinates_outgoing_primitive m t d p i u

/-- O'Connell, Section 8 and rowCoordinates: the first coordinate has only its outgoing factor. -/
theorem rowCoordinates_zero_factor (m : ℕ) (t : ℝ≥0)
    (d : Fin (m + 1) → C(Iic t, ℝ)) (p : Fin m → C(Iic t, ℝ)) (u : Iic t) :
    rowCoordinates m t d p 0 u = d 0 u + Real.log (rowPositiveFactors m t d p 0 u) := by
  -- The first scalar correction is the identity.
  have h := congrArg (fun f : C(Iic t, ℝ) => f u) (coordinates_recurrence m t d p 0)
  change rowCoordinates m t d p 0 u = d 0 u + rowPrimitive t _ u at h
  rw [outgoing_log] at h
  exact h

/-- O'Connell, Section 8 and rowScalar_integral: each positive coordinate is the driver plus the
logarithm of its factor minus the logarithm of its predecessor factor. -/
theorem rowCoordinates_succ_factor (m : ℕ) (t : ℝ≥0)
    (d : Fin (m + 1) → C(Iic t, ℝ)) (p : Fin m → C(Iic t, ℝ))
    (i : Fin m) (u : Iic t) :
    rowCoordinates m t d p i.succ u = d i.succ u +
      Real.log (rowPositiveFactors m t d p i.succ u) -
      Real.log (rowPositiveFactors m t d p i.castSucc u) := by
  -- The scalar correction subtracts the primitive of the actual coordinate.
  let a := d i.succ + rowPrimitive t (Fin.snoc (α := fun _ => C(Iic t, ℝ))
    (fun k => ⟨fun v => Real.exp (rowCoordinates m t d p k.succ v - p k v), by fun_prop⟩) 0 i.succ)
  have hx : rowCoordinates m t d p i.succ = rowScalar t a (p i) :=
    coordinates_recurrence m t d p i.succ
  have hs := (rowScalar_integral t a (p i) u).2
  have hb : (⟨fun v => Real.exp (rowCoordinates m t d p i.succ v - p i v), by fun_prop⟩ : C(Iic t, ℝ)) =
      ⟨fun v => Real.exp (rowScalar t a (p i) v - p i v), by fun_prop⟩ := by
    apply ContinuousMap.ext
    intro v
    simp only [ContinuousMap.coe_mk, hx]
  have ho := rowCoordinates_outgoing_primitive m t d p i u
  rw [hb, (rowPrimitive_occupation t _ u).2] at ho
  have hr := congrArg (fun f : C(Iic t, ℝ) => f u) hx
  change rowCoordinates m t d p i.succ u = (d i.succ u + rowPrimitive t _ u) - _ at hr
  rw [outgoing_log] at hr
  simp only [ContinuousMap.coe_mk] at ho
  change a u - Real.log (rowFactor t a (p i) u) = a u - _ at hs
  rw [ho] at hs
  simp only [ContinuousMap.coe_mk] at hr
  linarith

end PathLaws.Polymer.OCY
