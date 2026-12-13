module

public import PathLaws.Polymer.OCY.TodaRowLiftPositiveFactors

@[expose] public section

/-! # Finite-start logarithmic Toda sweep -/

open MeasureTheory Set
open scoped NNReal Topology

namespace PathLaws.Polymer.OCY

open RowLiftAux
open scoped BigOperators

/-- The positive factor in a single logarithmic sweep step, with the arbitrary
initial logarithmic factor prescribed in O'Connell, Section 8. -/
noncomputable def sweepFactor (t : ℝ≥0) (c : ℝ) (a b : C(Iic t, ℝ)) : C(Iic t, ℝ) :=
  ContinuousMap.const _ (Real.exp c) +
    rowPrimitive t ⟨fun u => Real.exp (b u - a u), by fun_prop⟩

/-- O'Connell, Section 8: the sweep factor has its prescribed positive initial value. -/
theorem sweepFactor_zero (t : ℝ≥0) (c : ℝ) (a b : C(Iic t, ℝ)) :
    sweepFactor t c a b ⟨0, t.2⟩ = Real.exp c := by
  -- The primitive vanishes at the initial time.
  change Real.exp c + rowPrimitive t _ _ = Real.exp c
  rw [rowPrimitive_zero, add_zero]

/-- O'Connell, Section 8: the exponential in a sweep step is integrable on
every elapsed prefix, and the factor is given by its integral. -/
theorem sweepFactor_integral (t : ℝ≥0) (c : ℝ) (a b : C(Iic t, ℝ)) (u : Iic t) :
    Integrable (fun v : Iic u.1 => Real.exp
      (b ⟨v.1, v.2.trans u.2⟩ - a ⟨v.1, v.2.trans u.2⟩))
      (occupationTimeMeasure u.1) ∧
    sweepFactor t c a b u = Real.exp c + ∫ v : Iic u.1, Real.exp
      (b ⟨v.1, v.2.trans u.2⟩ - a ⟨v.1, v.2.trans u.2⟩)
      ∂occupationTimeMeasure u.1 := by
  -- Transfer both the integral and its certificate from the running primitive.
  have h := rowPrimitive_occupation t
    (⟨fun v => Real.exp (b v - a v), by fun_prop⟩ : C(Iic t, ℝ)) u
  exact ⟨h.1, congrArg (fun z : ℝ => Real.exp c + z) h.2⟩

/-- O'Connell, Section 8: every sweep factor remains strictly positive. -/
theorem sweepFactor_pos (t : ℝ≥0) (c : ℝ) (a b : C(Iic t, ℝ)) (u : Iic t) :
    0 < sweepFactor t c a b u := by
  -- The exponential primitive is nonnegative on each elapsed prefix.
  rw [(sweepFactor_integral t c a b u).2]
  exact add_pos_of_pos_of_nonneg (Real.exp_pos c) (integral_nonneg fun _ => (Real.exp_pos _).le)

/-- The initial upper-minus-lower sum through a coordinate of the lower row. -/
def sweepPrefix (m : ℕ) (t : ℝ≥0) (x : Fin (m + 1) → ℝ)
    (p : C(Iic t, EuclideanSpace ℝ (Fin m))) (i : Fin m) : ℝ :=
  ∑ j ∈ Finset.Iic i, (x j.castSucc - p ⟨0, t.2⟩ j)

/-- O'Connell, Section 8: adjacent initial prefix sums differ by the corresponding
upper-minus-lower initial coordinate. -/
theorem sweepPrefix_adjacent (m : ℕ) (t : ℝ≥0) (x : Fin (m + 1) → ℝ)
    (p : C(Iic t, EuclideanSpace ℝ (Fin m))) (i j : Fin m)
    (hij : j.val = i.val + 1) :
    sweepPrefix m t x p j = sweepPrefix m t x p i +
      (x j.castSucc - p ⟨0, t.2⟩ j) := by
  -- The larger prefix adds exactly the new endpoint.
  have hs : Finset.Iic j = insert j (Finset.Iic i) := by
    ext k
    simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def]
    constructor
    · intro hk
      by_cases he : k = j
      · exact Or.inl he
      · right
        have hv : k.val ≠ j.val := fun hv => he (Fin.ext hv)
        omega
    · rintro (rfl | hk)
      · exact le_rfl
      · omega
  have hn : j ∉ Finset.Iic i := by
    simp only [Finset.mem_Iic, Fin.le_def]
    omega
  rw [sweepPrefix, hs, Finset.sum_insert hn, sweepPrefix]
  ring

/-- O'Connell, Section 8: the first prefix contains exactly the first pair. -/
theorem sweepPrefix_zero (m : ℕ) (t : ℝ≥0) (x : Fin (m + 2) → ℝ)
    (p : C(Iic t, EuclideanSpace ℝ (Fin (m + 1)))) :
    sweepPrefix (m + 1) t x p 0 = x 0 - p ⟨0, t.2⟩ 0 := by
  -- Only zero lies in the first prefix.
  have h : Finset.Iic (0 : Fin (m + 1)) = {0} := by
    ext j
    simp only [Finset.mem_Iic, Finset.mem_singleton]
    constructor
    · intro hj
      exact le_antisymm hj (Fin.zero_le j)
    · rintro rfl
      exact le_rfl
  rw [sweepPrefix, h, Finset.sum_singleton]
  rfl

/-- O'Connell, Section 8: the final prefix is the initial trace difference
after removing the last upper coordinate. -/
theorem sweepPrefix_last (m : ℕ) (t : ℝ≥0) (x : Fin (m + 2) → ℝ)
    (p : C(Iic t, EuclideanSpace ℝ (Fin (m + 1)))) :
    sweepPrefix (m + 1) t x p (Fin.last m) =
      (∑ j, x j) - (∑ j, p ⟨0, t.2⟩ j) - x (Fin.last (m + 1)) := by
  -- Split the upper trace at its last coordinate.
  have h : Finset.Iic (Fin.last m) = Finset.univ := by
    ext j
    simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
    exact Fin.le_last j
  rw [sweepPrefix, h]
  simp only [Finset.sum_sub_distrib]
  rw [Fin.sum_univ_castSucc x]
  ring

/-- The normalized positive factors of O'Connell's descending row sweep. -/
noncomputable def sweepNormalizedFactor (m : ℕ) (t : ℝ≥0)
    (x : Fin (m + 1) → ℝ) (p : C(Iic t, EuclideanSpace ℝ (Fin m)))
    (w : C(Iic t, ℝ)) (i : Fin m) : C(Iic t, ℝ) :=
  ContinuousMap.const _ (Real.exp (sweepPrefix m t x p i)) *
    rowPositiveFactors m t (rowDrive m t x p w) (rowLower m t p) i.castSucc

/-- O'Connell, Section 8 and `rowPositiveFactors_zero`: the normalized factor
starts at the exponential of the upper-minus-lower initial prefix sum. -/
theorem sweepNormalizedFactor_zero (m : ℕ) (t : ℝ≥0)
    (x : Fin (m + 1) → ℝ) (p : C(Iic t, EuclideanSpace ℝ (Fin m)))
    (w : C(Iic t, ℝ)) (i : Fin m) :
    sweepNormalizedFactor m t x p w i ⟨0, t.2⟩ =
      Real.exp (sweepPrefix m t x p i) := by
  -- The accepted unit-start factor is one at time zero.
  simp only [sweepNormalizedFactor, ContinuousMap.mul_apply, ContinuousMap.const_apply,
    rowPositiveFactors_zero, mul_one]

/-- O'Connell, Section 8 and `one_le_rowPositiveFactors`: each normalized
factor is strictly positive on the full compact horizon. -/
theorem sweepNormalizedFactor_pos (m : ℕ) (t : ℝ≥0)
    (x : Fin (m + 1) → ℝ) (p : C(Iic t, EuclideanSpace ℝ (Fin m)))
    (w : C(Iic t, ℝ)) (i : Fin m) (u : Iic t) :
    0 < sweepNormalizedFactor m t x p w i u := by
  -- Both the initial exponential and the accepted unit-start factor are positive.
  change 0 < Real.exp (sweepPrefix m t x p i) * _
  exact mul_pos (Real.exp_pos _) (lt_of_lt_of_le zero_lt_one
    (one_le_rowPositiveFactors m t _ _ _ u))

/-- O'Connell, Section 8 and `rowPositiveFactors_zero`: the logarithm of a
normalized factor is its initial prefix plus the accepted unit-factor logarithm. -/
theorem log_sweepNormalizedFactor (m : ℕ) (t : ℝ≥0)
    (x : Fin (m + 1) → ℝ) (p : C(Iic t, EuclideanSpace ℝ (Fin m)))
    (w : C(Iic t, ℝ)) (i : Fin m) (u : Iic t) :
    Real.log (sweepNormalizedFactor m t x p w i u) = sweepPrefix m t x p i +
      Real.log (rowPositiveFactors m t (rowDrive m t x p w) (rowLower m t p)
        i.castSucc u) := by
  -- Split the product of two positive factors before taking logarithms.
  change Real.log (Real.exp (sweepPrefix m t x p i) * _) = _
  rw [Real.log_mul (Real.exp_ne_zero _) (ne_of_gt (lt_of_lt_of_le zero_lt_one
    (one_le_rowPositiveFactors m t _ _ _ u))), Real.log_exp]

/-- O'Connell, Section 8 and `rowPositiveFactors_cast`: each normalized factor
is its initial exponential plus the integral of its scaled outgoing input. -/
theorem sweepNormalizedFactor_integral (m : ℕ) (t : ℝ≥0)
    (x : Fin (m + 1) → ℝ) (p : C(Iic t, EuclideanSpace ℝ (Fin m)))
    (w : C(Iic t, ℝ)) (i : Fin m) (u : Iic t) :
    let d := rowDrive m t x p w
    let q := rowLower m t p
    let F := rowPositiveFactors m t d q
    let c := Real.exp (sweepPrefix m t x p i)
    Integrable (fun v : Iic u.1 => c *
      (Real.exp (d i.succ ⟨v.1, v.2.trans u.2⟩ - q i ⟨v.1, v.2.trans u.2⟩) *
        F i.succ ⟨v.1, v.2.trans u.2⟩)) (occupationTimeMeasure u.1) ∧
    sweepNormalizedFactor m t x p w i u = c +
      ∫ v : Iic u.1, c *
        (Real.exp (d i.succ ⟨v.1, v.2.trans u.2⟩ - q i ⟨v.1, v.2.trans u.2⟩) *
          F i.succ ⟨v.1, v.2.trans u.2⟩) ∂occupationTimeMeasure u.1 := by
  intro d q F c
  -- Pull the fixed initial normalization through the certified primitive.
  let f : C(Iic t, ℝ) := ⟨fun v => Real.exp (d i.succ v - q i v) * F i.succ v,
    by fun_prop⟩
  have h := rowPrimitive_occupation t f u
  refine ⟨h.1.const_mul c, ?_⟩
  rw [integral_const_mul]
  change sweepNormalizedFactor m t x p w i u = c + c *
    ∫ v : Iic u.1, f ⟨v.1, v.2.trans u.2⟩ ∂occupationTimeMeasure u.1
  rw [← h.2]
  change c * rowPositiveFactors m t d q i.castSucc u = c + c * rowPrimitive t f u
  rw [rowPositiveFactors_cast]
  change c * (1 + rowPrimitive t f u) = c + c * rowPrimitive t f u
  ring

/-- The continuous logarithm of a normalized sweep factor. -/
noncomputable def sweepLog (m : ℕ) (t : ℝ≥0)
    (x : Fin (m + 1) → ℝ) (p : C(Iic t, EuclideanSpace ℝ (Fin m)))
    (w : C(Iic t, ℝ)) (i : Fin m) : C(Iic t, ℝ) :=
  ⟨fun u => Real.log (sweepNormalizedFactor m t x p w i u),
    (sweepNormalizedFactor m t x p w i).continuous.log
      (fun u => (sweepNormalizedFactor_pos m t x p w i u).ne')⟩

/-- The lower paths and trace-normalized scalar path before the sweep. -/
def sweepFree (m : ℕ) (t : ℝ≥0) (x : Fin (m + 1) → ℝ)
    (p : C(Iic t, EuclideanSpace ℝ (Fin m))) (w : C(Iic t, ℝ)) :
    Fin (m + 1) → C(Iic t, ℝ) :=
  Fin.snoc (rowLower m t p)
    (w - ContinuousMap.const _ (w ⟨0, t.2⟩) +
      ContinuousMap.const _ ((∑ j, x j) - ∑ j, p ⟨0, t.2⟩ j))

/-- The coordinate sum of the descending logarithmic updates. -/
noncomputable def sweepOutput (m : ℕ) (t : ℝ≥0) (x : Fin (m + 1) → ℝ)
    (p : C(Iic t, EuclideanSpace ℝ (Fin m))) (w : C(Iic t, ℝ))
    (j : Fin (m + 1)) : C(Iic t, ℝ) :=
  sweepFree m t x p w j + Fin.snoc (α := fun _ => C(Iic t, ℝ)) (sweepLog m t x p w) 0 j -
    Fin.cons (α := fun _ => C(Iic t, ℝ)) 0 (sweepLog m t x p w) j

/-- The successor coordinate immediately before the update at a lower index. -/
noncomputable def sweepCurrentNext (m : ℕ) (t : ℝ≥0) (x : Fin (m + 1) → ℝ)
    (p : C(Iic t, EuclideanSpace ℝ (Fin m))) (w : C(Iic t, ℝ))
    (i : Fin m) : C(Iic t, ℝ) :=
  sweepFree m t x p w i.succ +
    Fin.snoc (α := fun _ => C(Iic t, ℝ)) (sweepLog m t x p w) 0 i.succ

/-- O'Connell, Section 8: the as-yet uncorrected successor is the accepted
driver plus the initial prefix and logarithm of its outgoing unit factor. -/
theorem sweepCurrentNext_eq (m : ℕ) (t : ℝ≥0) (x : Fin (m + 1) → ℝ)
    (p : C(Iic t, EuclideanSpace ℝ (Fin m))) (w : C(Iic t, ℝ))
    (i : Fin m) (u : Iic t) :
    sweepCurrentNext m t x p w i u = rowDrive m t x p w i.succ u +
      sweepPrefix m t x p i + Real.log
        (rowPositiveFactors m t (rowDrive m t x p w) (rowLower m t p) i.succ u) := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    cases i using Fin.lastCases with
    | last =>
      -- At the terminal coordinate the trace shift is the last prefix.
      simp only [sweepCurrentNext, Fin.succ_last, sweepFree, Fin.snoc_last,
        ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.const_apply,
        add_zero, rowDrive, rowPositiveFactors_last,
        ContinuousMap.one_apply, Real.log_one]
      rw [sweepPrefix_last]
      ring
    | cast i =>
      -- For an interior coordinate, consecutive prefixes account for the shift.
      simp only [sweepCurrentNext, Fin.succ_castSucc, sweepFree, Fin.snoc_castSucc,
        ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.const_apply,
        rowDrive, rowLower, ContinuousMap.coe_mk, sweepLog, log_sweepNormalizedFactor]
      rw [sweepPrefix_adjacent (m + 1) t x p i.castSucc i.succ rfl]
      ring

/-- O'Connell, Section 8: each descending factor is the prescribed initial
exponential plus the integral of the current adjacent-coordinate exponential,
with integrability on every elapsed prefix. -/
theorem sweepNormalizedFactor_step (m : ℕ) (t : ℝ≥0)
    (x : Fin (m + 1) → ℝ) (p : C(Iic t, EuclideanSpace ℝ (Fin m)))
    (w : C(Iic t, ℝ)) (i : Fin m) (u : Iic t) :
    Integrable (fun v : Iic u.1 => Real.exp
      (sweepCurrentNext m t x p w i ⟨v.1, v.2.trans u.2⟩ -
        p ⟨v.1, v.2.trans u.2⟩ i)) (occupationTimeMeasure u.1) ∧
    sweepNormalizedFactor m t x p w i u = Real.exp (sweepPrefix m t x p i) +
      ∫ v : Iic u.1, Real.exp
        (sweepCurrentNext m t x p w i ⟨v.1, v.2.trans u.2⟩ -
          p ⟨v.1, v.2.trans u.2⟩ i) ∂occupationTimeMeasure u.1 := by
  -- The current successor is the next free coordinate plus its outgoing update.
  have he (v : Iic t) :
      Real.exp (sweepCurrentNext m t x p w i v - p v i) =
        Real.exp (sweepPrefix m t x p i) *
          (Real.exp (rowDrive m t x p w i.succ v - rowLower m t p i v) *
            rowPositiveFactors m t (rowDrive m t x p w) (rowLower m t p) i.succ v) := by
    rw [sweepCurrentNext_eq]
    change Real.exp (_ - rowLower m t p i v) = _
    have hp : 0 < rowPositiveFactors m t (rowDrive m t x p w) (rowLower m t p) i.succ v :=
      lt_of_lt_of_le zero_lt_one (one_le_rowPositiveFactors m t _ _ _ v)
    rw [show rowDrive m t x p w i.succ v + sweepPrefix m t x p i +
      Real.log (rowPositiveFactors m t (rowDrive m t x p w) (rowLower m t p) i.succ v) -
      rowLower m t p i v = sweepPrefix m t x p i +
        (rowDrive m t x p w i.succ v - rowLower m t p i v) +
        Real.log (rowPositiveFactors m t (rowDrive m t x p w) (rowLower m t p) i.succ v) by ring,
      Real.exp_add, Real.exp_add, Real.exp_log hp]
    ring
  -- Replace the scaled integrand in the certified factor recurrence.
  simpa only [he] using sweepNormalizedFactor_integral m t x p w i u

/-- O'Connell, Section 8 and `rowCoordinates_zero_factor` and
`rowCoordinates_succ_factor`: the accumulated normalized logarithmic updates
give the finite-start row lift. -/
theorem rowLift_eq_sweepOutput (m : ℕ) (t : ℝ≥0) (x : Fin (m + 1) → ℝ)
    (p : C(Iic t, EuclideanSpace ℝ (Fin m))) (w : C(Iic t, ℝ))
    (u : Iic t) (j : Fin (m + 1)) :
    rowLift m t x p w u j = sweepOutput m t x p w j u := by
  cases m with
  | zero =>
    -- Rank zero has no logarithmic update.
    have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
    subst j
    change rowCoordinates 0 t (rowDrive 0 t x p w) (rowLower 0 t p) 0 u = _
    rw [rowCoordinates_zero_factor]
    have hf : rowPositiveFactors 0 t (rowDrive 0 t x p w) (rowLower 0 t p) 0 = 1 :=
      rowPositiveFactors_last 0 t _ _
    rw [hf]
    simp [rowDrive, sweepOutput, sweepFree, Fin.snoc, Fin.cons, add_comm]
  | succ m =>
    cases j using Fin.cases with
    | zero =>
      -- The first coordinate receives only the first factor.
      change rowCoordinates (m + 1) t _ _ 0 u = _
      rw [rowCoordinates_zero_factor]
      simp [sweepOutput, sweepFree, Fin.snoc, Fin.cons, rowLower, sweepLog,
        log_sweepNormalizedFactor, sweepPrefix_zero, rowDrive]
      ring
    | succ i =>
      -- Interior coordinates receive one factor and lose the preceding one.
      change rowCoordinates (m + 1) t _ _ i.succ u = _
      rw [rowCoordinates_succ_factor]
      simp only [sweepOutput, Fin.cons_succ, ContinuousMap.add_apply, ContinuousMap.sub_apply]
      cases i using Fin.lastCases with
      | last =>
        -- At the last coordinate the free trace shift supplies the final prefix.
        simp only [Fin.succ_last, rowPositiveFactors_last, ContinuousMap.one_apply,
          Real.log_one, add_zero, sweepFree, Fin.snoc_last,
          ContinuousMap.add_apply, ContinuousMap.sub_apply,
          ContinuousMap.const_apply, ContinuousMap.zero_apply, sweepLog,
          ContinuousMap.coe_mk, log_sweepNormalizedFactor, rowDrive]
        rw [sweepPrefix_last]
        ring
      | cast i =>
        -- Adjacent prefixes account for the shift in the free lower path.
        simp only [Fin.succ_castSucc, sweepFree, Fin.snoc_castSucc,
          ContinuousMap.add_apply, ContinuousMap.sub_apply,
          ContinuousMap.const_apply, rowLower, ContinuousMap.coe_mk, sweepLog,
          log_sweepNormalizedFactor, rowDrive]
        have hp := sweepPrefix_adjacent (m + 1) t x p i.castSucc i.succ rfl
        rw [hp]
        ring

/-- O'Connell, Section 8: the normalized sweep starts at the prescribed upper
row, including rank zero and a zero-length horizon. -/
theorem sweepOutput_zero (m : ℕ) (t : ℝ≥0) (x : Fin (m + 1) → ℝ)
    (p : C(Iic t, EuclideanSpace ℝ (Fin m))) (w : C(Iic t, ℝ))
    (j : Fin (m + 1)) : sweepOutput m t x p w j ⟨0, t.2⟩ = x j := by
  -- At zero all accepted unit factors are one and every free driver starts at x.
  rw [← rowLift_eq_sweepOutput]
  have hd (k : Fin (m + 1)) : rowDrive m t x p w k ⟨0, t.2⟩ = x k := by
    cases k using Fin.lastCases with
    | last => simp [rowDrive]
    | cast i => simp [rowDrive, rowLower]
  change rowCoordinates m t (rowDrive m t x p w) (rowLower m t p) j ⟨0, t.2⟩ = x j
  cases j using Fin.cases with
  | zero =>
    rw [rowCoordinates_zero_factor, rowPositiveFactors_zero, Real.log_one, add_zero, hd]
  | succ i =>
    rw [rowCoordinates_succ_factor, rowPositiveFactors_zero, rowPositiveFactors_zero,
      Real.log_one, add_zero, sub_zero, hd]

/-- O'Connell, Section 8: every initial sweep prefix has the prescribed upper
row's prefix sum. -/
theorem sweepOutput_zero_prefix (m : ℕ) (t : ℝ≥0) (x : Fin (m + 1) → ℝ)
    (p : C(Iic t, EuclideanSpace ℝ (Fin m))) (w : C(Iic t, ℝ))
    (j : Fin (m + 1)) :
    (∑ k ∈ Finset.Iic j, sweepOutput m t x p w k ⟨0, t.2⟩) =
      ∑ k ∈ Finset.Iic j, x k := by
  -- Sum the verified initial coordinate identities over the prefix.
  apply Finset.sum_congr rfl
  intro k _
  exact sweepOutput_zero m t x p w k

end PathLaws.Polymer.OCY
