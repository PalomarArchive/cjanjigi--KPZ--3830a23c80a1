module

public import PathLaws.Polymer.OCY.TodaRowLiftScalarSmoothness

@[expose] public section

/-! # Finite-start Toda row paths

The descending construction solves O’Connell’s triangular equations in Section 8.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace PathLaws.Polymer.OCY

open RowLiftAux

/-- The scalar correction at a coordinate of the finite-start row. -/
noncomputable def rowCorrection (m : ℕ) (t : ℝ≥0) (p : Fin m → C(Iic t, ℝ))
    (j : Fin (m + 1)) (a : C(Iic t, ℝ)) : C(Iic t, ℝ) :=
  Fin.cases a (fun i => rowScalar t a (p i)) j

/-- The finite-start row coordinates, constructed from right to left. -/
noncomputable def rowCoordinates (m : ℕ) (t : ℝ≥0)
    (d : Fin (m + 1) → C(Iic t, ℝ)) (p : Fin m → C(Iic t, ℝ)) :
    Fin (m + 1) → C(Iic t, ℝ) :=
  -- Compute the last coordinate first; each predecessor uses only its known successor.
  Fin.reverseInduction (rowCorrection m t p (Fin.last m) (d (Fin.last m)))
    (fun i next => rowCorrection m t p i.castSucc
      (d i.castSucc + rowPrimitive t
        ⟨fun u => Real.exp (next u - p i u), by fun_prop⟩))

private theorem rowCoordinates_cast (m : ℕ) (t : ℝ≥0)
    (d : Fin (m + 1) → C(Iic t, ℝ)) (p : Fin m → C(Iic t, ℝ)) (i : Fin m) :
    rowCoordinates m t d p i.castSucc = rowCorrection m t p i.castSucc
      (d i.castSucc + rowPrimitive t
        ⟨fun u => Real.exp (rowCoordinates m t d p i.succ u - p i u), by fun_prop⟩) := by
  rw [rowCoordinates, Fin.reverseInduction_castSucc]
  rfl

private theorem rowCoordinates_last (m : ℕ) (t : ℝ≥0)
    (d : Fin (m + 1) → C(Iic t, ℝ)) (p : Fin m → C(Iic t, ℝ)) :
    rowCoordinates m t d p (Fin.last m) = rowCorrection m t p (Fin.last m) (d (Fin.last m)) := by
  rw [rowCoordinates, Fin.reverseInduction_last]

/-- The descending coordinate construction is jointly smooth, using
`contDiff_rowScalar` and `contDiff_rowPrimitive` at each step. -/
theorem contDiff_rowCoordinates (m : ℕ) (t : ℝ≥0) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun dp : (Fin (m + 1) → C(Iic t, ℝ)) ×
      (Fin m → C(Iic t, ℝ)) => rowCoordinates m t dp.1 dp.2) := by
  have hc (j : Fin (m + 1)) : ContDiff ℝ n
      (fun pa : (Fin m → C(Iic t, ℝ)) × C(Iic t, ℝ) =>
        rowCorrection m t pa.1 j pa.2) := by
    -- The first coordinate is unchanged; the others use the scalar solution.
    cases j using Fin.cases with
    | zero => exact contDiff_snd
    | succ i =>
      exact (contDiff_rowScalar t n).comp
        (contDiff_snd.prodMk ((contDiff_apply ℝ _ i).comp contDiff_fst))
  apply contDiff_pi.mpr
  intro j
  induction j using Fin.reverseInduction with
  | last =>
    -- The last coordinate has no outgoing primitive.
    simp only [rowCoordinates, Fin.reverseInduction_last]
    exact (hc (Fin.last m)).comp
      (contDiff_snd.prodMk ((contDiff_apply ℝ _ (Fin.last m)).comp contDiff_fst))
  | @cast i ih =>
    -- Exponentiate the difference from the known successor and integrate it.
    have he := (contDiff_path_exp t n).comp
      (ih.sub ((contDiff_apply ℝ _ i).comp contDiff_snd))
    rw [show (fun dp : (Fin (m + 1) → C(Iic t, ℝ)) ×
        (Fin m → C(Iic t, ℝ)) => rowCoordinates m t dp.1 dp.2 i.castSucc) =
        (fun dp => rowCorrection m t dp.2 i.castSucc
          (dp.1 i.castSucc + rowPrimitive t
            ⟨fun u => Real.exp (rowCoordinates m t dp.1 dp.2 i.succ u - dp.2 i u),
              by fun_prop⟩)) from funext fun dp => rowCoordinates_cast m t dp.1 dp.2 i]
    exact (hc i.castSucc).comp (contDiff_snd.prodMk
      (((contDiff_apply ℝ _ i.castSucc).comp contDiff_fst).add
        ((contDiff_rowPrimitive t n).comp he)))

private theorem continuous_rowCorrection (m : ℕ) (t : ℝ≥0) (j : Fin (m + 1)) :
    Continuous (fun pa : (Fin m → C(Iic t, ℝ)) × C(Iic t, ℝ) =>
      rowCorrection m t pa.1 j pa.2) := by
  cases j using Fin.cases with
  | zero => exact continuous_snd
  | succ i =>
    exact (continuous_rowScalar t).comp
      (continuous_snd.prodMk ((continuous_apply i).comp continuous_fst))

private theorem continuous_rowCoordinates (m : ℕ) (t : ℝ≥0) :
    Continuous (fun dp : (Fin (m + 1) → C(Iic t, ℝ)) × (Fin m → C(Iic t, ℝ)) =>
      rowCoordinates m t dp.1 dp.2) := by
  apply continuous_pi
  intro j
  induction j using Fin.reverseInduction with
  | last =>
    simp only [rowCoordinates, Fin.reverseInduction_last]
    exact (continuous_rowCorrection m t (Fin.last m)).comp
      (continuous_snd.prodMk ((continuous_apply (Fin.last m)).comp continuous_fst))
  | @cast i ih =>
    have hc : Continuous (fun dp : (Fin (m + 1) → C(Iic t, ℝ)) ×
        (Fin m → C(Iic t, ℝ)) => (⟨fun u =>
          Real.exp (rowCoordinates m t dp.1 dp.2 i.succ u - dp.2 i u), by fun_prop⟩ :
          C(Iic t, ℝ))) := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact ((continuous_eval.comp ((ih.comp continuous_fst).prodMk continuous_snd)).sub
        (continuous_eval.comp (((continuous_apply i).comp continuous_fst.snd).prodMk
          continuous_snd))).rexp
    simp only [rowCoordinates, Fin.reverseInduction_castSucc]
    change Continuous (fun dp : (Fin (m + 1) → C(Iic t, ℝ)) ×
      (Fin m → C(Iic t, ℝ)) => rowCorrection m t dp.2 i.castSucc
        (dp.1 i.castSucc + rowPrimitive t _))
    exact (continuous_rowCorrection m t i.castSucc).comp
      (continuous_snd.prodMk (((continuous_apply i.castSucc).comp continuous_fst).add
        ((continuous_rowPrimitive t).comp hc)))

private theorem rowCoordinates_zero (m : ℕ) (t : ℝ≥0)
    (d : Fin (m + 1) → C(Iic t, ℝ)) (p : Fin m → C(Iic t, ℝ))
    (j : Fin (m + 1)) : rowCoordinates m t d p j ⟨0, t.2⟩ = d j ⟨0, t.2⟩ := by
  have hcorr (j : Fin (m + 1)) (a : C(Iic t, ℝ)) :
      rowCorrection m t p j a ⟨0, t.2⟩ = a ⟨0, t.2⟩ := by
    cases j using Fin.cases with
    | zero => rfl
    | succ i => exact rowScalar_zero t a (p i)
  cases j using Fin.lastCases with
  | last => simpa only [rowCoordinates, Fin.reverseInduction_last] using hcorr (Fin.last m) _
  | cast i =>
    rw [rowCoordinates, Fin.reverseInduction_castSucc, hcorr]
    change d i.castSucc _ + rowPrimitive t _ _ = _
    rw [rowPrimitive_zero, add_zero]

private theorem rowCoordinates_recurrence (m : ℕ) (t : ℝ≥0)
    (d : Fin (m + 1) → C(Iic t, ℝ)) (p : Fin m → C(Iic t, ℝ))
    (j : Fin (m + 1)) :
    let X := rowCoordinates m t d p
    let b := fun i : Fin m => (⟨fun u => Real.exp (X i.succ u - p i u), by fun_prop⟩ :
      C(Iic t, ℝ))
    X j = rowCorrection m t p j (d j + rowPrimitive t (Fin.snoc (α := fun _ => C(Iic t, ℝ)) b (0 : C(Iic t, ℝ)) j)) := by
  dsimp only
  cases j using Fin.lastCases with
  | last =>
    have hzero : rowPrimitive t 0 = 0 := by
      apply ContinuousMap.ext
      intro u
      exact intervalIntegral.integral_zero
    simp only [rowCoordinates, Fin.reverseInduction_last, Fin.snoc_last, hzero, add_zero]
  | cast i =>
    rw [Fin.snoc_castSucc, rowCoordinates, Fin.reverseInduction_castSucc]
    rfl

private theorem rowCoordinates_integral (m : ℕ) (t : ℝ≥0)
    (d : Fin (m + 1) → C(Iic t, ℝ)) (p : Fin m → C(Iic t, ℝ))
    (j : Fin (m + 1)) (u : Iic t) :
    let X := rowCoordinates m t d p
    let b := fun i : Fin m => (⟨fun v => Real.exp (X i.succ v - p i v), by fun_prop⟩ :
      C(Iic t, ℝ))
    let f := Fin.snoc (α := fun _ => C(Iic t, ℝ)) b (0 : C(Iic t, ℝ)) j - Fin.cons (α := fun _ => C(Iic t, ℝ)) (0 : C(Iic t, ℝ)) b j
    Integrable (fun v : Iic u.1 => f ⟨v.1, v.2.trans u.2⟩) (occupationTimeMeasure u.1) ∧
      X j u = d j u + ∫ v : Iic u.1, f ⟨v.1, v.2.trans u.2⟩
        ∂occupationTimeMeasure u.1 := by
  intro X b f
  have ho := rowPrimitive_occupation t (Fin.snoc (α := fun _ => C(Iic t, ℝ)) b (0 : C(Iic t, ℝ)) j) u
  have hi := rowPrimitive_occupation t (Fin.cons (α := fun _ => C(Iic t, ℝ)) (0 : C(Iic t, ℝ)) b j) u
  refine ⟨ho.1.sub hi.1, ?_⟩
  change X j u = d j u + ∫ v : Iic u.1,
    ((Fin.snoc (α := fun _ => C(Iic t, ℝ)) b (0 : C(Iic t, ℝ)) j) ⟨v.1, v.2.trans u.2⟩ - (Fin.cons (α := fun _ => C(Iic t, ℝ)) (0 : C(Iic t, ℝ)) b j) ⟨v.1, v.2.trans u.2⟩)
      ∂occupationTimeMeasure u.1
  rw [integral_sub ho.1 hi.1, ← ho.2, ← hi.2, ← add_sub_assoc]
  have hr := rowCoordinates_recurrence m t d p j
  change X j = rowCorrection m t p j (d j + rowPrimitive t (Fin.snoc (α := fun _ => C(Iic t, ℝ)) b (0 : C(Iic t, ℝ)) j)) at hr
  cases j using Fin.cases with
  | zero =>
    rw [Fin.cons_zero]
    have hz : rowPrimitive t 0 u = 0 := intervalIntegral.integral_zero
    rw [hz, sub_zero]
    exact congrArg (fun h : C(Iic t, ℝ) => h u) hr
  | succ i =>
    let a := d i.succ + rowPrimitive t (Fin.snoc (α := fun _ => C(Iic t, ℝ)) b (0 : C(Iic t, ℝ)) i.succ)
    have hscalar := rowScalar_integral t a (p i) u
    have hb : Fin.cons (α := fun _ => C(Iic t, ℝ)) (0 : C(Iic t, ℝ)) b i.succ =
        (⟨fun v => Real.exp (rowScalar t a (p i) v - p i v), by fun_prop⟩ : C(Iic t, ℝ)) := by
      apply ContinuousMap.ext
      intro v
      change Real.exp (X i.succ v - p i v) = _
      rw [hr]
      rfl
    rw [hb, (rowPrimitive_occupation t
      (⟨fun v => Real.exp (rowScalar t a (p i) v - p i v), by fun_prop⟩ : C(Iic t, ℝ)) u).2]
    change X i.succ u = a u - _
    rw [hr]
    exact hscalar.2

/-- The scalar coordinate paths of the lower row. -/
def rowLower (m : ℕ) (t : ℝ≥0) (p : C(Iic t, EuclideanSpace ℝ (Fin m)))
    (i : Fin m) : C(Iic t, ℝ) :=
  ⟨fun u => p u i, (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i).comp p.continuous⟩

/-- The finite-start free drivers for the row. -/
def rowDrive (m : ℕ) (t : ℝ≥0) (x : Fin (m + 1) → ℝ)
    (p : C(Iic t, EuclideanSpace ℝ (Fin m))) (w : C(Iic t, ℝ))
    (j : Fin (m + 1)) : C(Iic t, ℝ) :=
  ContinuousMap.const _ (x j) + Fin.snoc (α := fun _ => C(Iic t, ℝ))
    (fun i => rowLower m t p i - ContinuousMap.const _ (p ⟨0, t.2⟩ i))
    (w - ContinuousMap.const _ (w ⟨0, t.2⟩)) j

/-- The deterministic finite-start Toda row path. -/
noncomputable def rowLift (m : ℕ) (t : ℝ≥0) (x : Fin (m + 1) → ℝ)
    (p : C(Iic t, EuclideanSpace ℝ (Fin m))) (w : C(Iic t, ℝ)) :
    C(Iic t, Fin (m + 1) → ℝ) :=
  ⟨fun u j => rowCoordinates m t (rowDrive m t x p w) (rowLower m t p) j u,
    continuous_pi fun j => (rowCoordinates m t (rowDrive m t x p w)
      (rowLower m t p) j).continuous⟩

private theorem continuous_rowLift (m : ℕ) (t : ℝ≥0) :
    Continuous (fun z : (Fin (m + 1) → ℝ) × C(Iic t, EuclideanSpace ℝ (Fin m)) ×
      C(Iic t, ℝ) => rowLift m t z.1 z.2.1 z.2.2) := by
  have hp : Continuous (fun p : C(Iic t, EuclideanSpace ℝ (Fin m)) => rowLower m t p) := by
    apply continuous_pi
    intro i
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i).comp continuous_eval
  have hd : Continuous (fun z : (Fin (m + 1) → ℝ) × C(Iic t, EuclideanSpace ℝ (Fin m)) ×
      C(Iic t, ℝ) => rowDrive m t z.1 z.2.1 z.2.2) := by
    apply continuous_pi
    intro j
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hx : Continuous (fun zu : ((Fin (m + 1) → ℝ) ×
        C(Iic t, EuclideanSpace ℝ (Fin m)) × C(Iic t, ℝ)) × Iic t => zu.1.1 j) :=
      (continuous_apply j).comp continuous_fst.fst
    cases j using Fin.lastCases with
    | last =>
      simp only [rowDrive, Fin.snoc_last, ContinuousMap.add_apply, ContinuousMap.sub_apply,
        ContinuousMap.const_apply]
      exact hx.add ((continuous_eval.comp (continuous_fst.snd.snd.prodMk continuous_snd)).sub
        ((continuous_eval_const (⟨0, t.2⟩ : Iic t)).comp continuous_fst.snd.snd))
    | cast i =>
      simp only [rowDrive, Fin.snoc_castSucc, ContinuousMap.add_apply, ContinuousMap.sub_apply,
        ContinuousMap.const_apply, rowLower, ContinuousMap.coe_mk]
      exact hx.add (((PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i).comp
        (continuous_eval.comp (continuous_fst.snd.fst.prodMk continuous_snd))).sub
        ((PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i).comp
          ((continuous_eval_const (⟨0, t.2⟩ : Iic t)).comp continuous_fst.snd.fst)))
  have hX := (continuous_rowCoordinates m t).comp (hd.prodMk (hp.comp continuous_snd.fst))
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_pi
  intro j
  exact continuous_eval.comp (((continuous_apply j).comp (hX.comp continuous_fst)).prodMk
    continuous_snd)

private theorem rowLift_zero (m : ℕ) (t : ℝ≥0) (x : Fin (m + 1) → ℝ)
    (p : C(Iic t, EuclideanSpace ℝ (Fin m))) (w : C(Iic t, ℝ)) :
    rowLift m t x p w ⟨0, t.2⟩ = x := by
  funext j
  rw [show rowLift m t x p w ⟨0, t.2⟩ j =
    rowCoordinates m t (rowDrive m t x p w) (rowLower m t p) j ⟨0, t.2⟩ from rfl,
    rowCoordinates_zero]
  cases j using Fin.lastCases with
  | last =>
    simp only [rowDrive, Fin.snoc_last, ContinuousMap.add_apply, ContinuousMap.sub_apply,
      ContinuousMap.const_apply, sub_self, add_zero]
  | cast i =>
    simp only [rowDrive, Fin.snoc_castSucc, ContinuousMap.add_apply, ContinuousMap.sub_apply,
      ContinuousMap.const_apply, rowLower, ContinuousMap.coe_mk, sub_self, add_zero]

private theorem rowCoordinates_prefix (m : ℕ) (s q : ℝ≥0)
    (d : Fin (m + 1) → C(Iic (s + q), ℝ)) (p : Fin m → C(Iic (s + q), ℝ))
    (j : Fin (m + 1)) :
    rowCoordinates m s (fun i => rowPrefix s q (d i)) (fun i => rowPrefix s q (p i)) j =
      rowPrefix s q (rowCoordinates m (s + q) d p j) := by
  have hc (j : Fin (m + 1)) (a : C(Iic (s + q), ℝ)) :
      rowCorrection m s (fun i => rowPrefix s q (p i)) j (rowPrefix s q a) =
        rowPrefix s q (rowCorrection m (s + q) p j a) := by
    cases j using Fin.cases with
    | zero => rfl
    | succ i => exact rowScalar_prefix s q a (p i)
  induction j using Fin.reverseInduction with
  | last =>
    simpa only [rowCoordinates, Fin.reverseInduction_last] using hc (Fin.last m) (d _)
  | @cast i ih =>
    have he : (⟨fun u => Real.exp ((rowCoordinates m s
        (fun j => rowPrefix s q (d j)) (fun j => rowPrefix s q (p j)) i.succ) u -
        rowPrefix s q (p i) u), by fun_prop⟩ : C(Iic s, ℝ)) =
        rowPrefix s q (⟨fun u => Real.exp (rowCoordinates m (s + q) d p i.succ u - p i u),
          by fun_prop⟩ : C(Iic (s + q), ℝ)) := by rw [ih]; rfl
    rw [rowCoordinates_cast, rowCoordinates_cast]
    rw [he, rowPrimitive_prefix]
    have ha (a b : C(Iic (s + q), ℝ)) : rowPrefix s q a + rowPrefix s q b =
        rowPrefix s q (a + b) := by
      apply ContinuousMap.ext
      intro u
      rfl
    rw [ha]
    exact hc i.castSucc _

private theorem rowCoordinates_tail (m : ℕ) (s q : ℝ≥0)
    (d : Fin (m + 1) → C(Iic (s + q), ℝ)) (p : Fin m → C(Iic (s + q), ℝ))
    (j : Fin (m + 1)) :
    let r : Iic (s + q) := ⟨s, (show s ≤ s + q from le_self_add)⟩
    let X := rowCoordinates m (s + q) d p
    rowCoordinates m q (fun i => rowTail s q (d i) + ContinuousMap.const _ (X i r - d i r))
      (fun i => rowTail s q (p i)) j = rowTail s q (X j) := by
  intro r X
  -- Splitting the outgoing primitive determines the restarted free input.
  let d' := fun i => rowTail s q (d i) + ContinuousMap.const _ (X i r - d i r)
  have hc (j : Fin (m + 1)) (a : C(Iic (s + q), ℝ)) :
      rowCorrection m q (fun i => rowTail s q (p i)) j
        (rowTail s q a + ContinuousMap.const _ (rowCorrection m (s + q) p j a r - a r)) =
      rowTail s q (rowCorrection m (s + q) p j a) := by
    cases j using Fin.cases with
    | zero =>
      apply ContinuousMap.ext
      intro u
      change a _ + (a r - a r) = a _
      rw [sub_self, add_zero]
    | succ i => exact rowScalar_tail_offset s q a (p i)
  change rowCoordinates m q d' (fun i => rowTail s q (p i)) j = rowTail s q (X j)
  induction j using Fin.reverseInduction with
  | last =>
    simpa only [d', X, rowCoordinates_last] using hc (Fin.last m) (d (Fin.last m))
  | @cast i ih =>
    let b : C(Iic (s + q), ℝ) := ⟨fun u => Real.exp (X i.succ u - p i u), by fun_prop⟩
    let a := d i.castSucc + rowPrimitive (s + q) b
    have hr : X i.castSucc = rowCorrection m (s + q) p i.castSucc a :=
      rowCoordinates_cast m (s + q) d p i
    have he : (⟨fun u => Real.exp (rowCoordinates m q d' (fun i => rowTail s q (p i))
        i.succ u - rowTail s q (p i) u), by fun_prop⟩ : C(Iic q, ℝ)) = rowTail s q b := by
      rw [ih]
      rfl
    have ha : d' i.castSucc + rowPrimitive q (rowTail s q b) =
        rowTail s q a + ContinuousMap.const _
          (rowCorrection m (s + q) p i.castSucc a r - a r) := by
      apply ContinuousMap.ext
      intro u
      have hs := rowPrimitive_tail s q b u
      have hx := congrArg (fun f : C(Iic (s + q), ℝ) => f r) hr
      change (d i.castSucc _ + (X i.castSucc r - d i.castSucc r)) +
        rowPrimitive q (rowTail s q b) u =
        (d i.castSucc _ + rowPrimitive (s + q) b _) +
          (rowCorrection m (s + q) p i.castSucc a r -
            (d i.castSucc r + rowPrimitive (s + q) b r))
      dsimp only [ContinuousMap.coe_mk]
      rw [hs, hx]
      ring
    rw [rowCoordinates_cast, he, ha, hc]
    exact congrArg (rowTail s q) hr.symm

private theorem row_snoc_eval (m : ℕ) (t : ℝ≥0) (b : Fin m → C(Iic t, ℝ))
    (j : Fin (m + 1)) (u : Iic t) :
    (Fin.snoc (α := fun _ => C(Iic t, ℝ)) b 0 j) u =
      Fin.snoc (α := fun _ => ℝ) (fun i => b i u) 0 j := by
  cases j using Fin.lastCases with
  | last => simp only [Fin.snoc_last, ContinuousMap.zero_apply]
  | cast i => simp only [Fin.snoc_castSucc]

private theorem row_cons_eval (m : ℕ) (t : ℝ≥0) (b : Fin m → C(Iic t, ℝ))
    (j : Fin (m + 1)) (u : Iic t) :
    (Fin.cons (α := fun _ => C(Iic t, ℝ)) 0 b j) u =
      Fin.cons (α := fun _ => ℝ) 0 (fun i => b i u) j := by
  cases j using Fin.cases with
  | zero => simp only [Fin.cons_zero, ContinuousMap.zero_apply]
  | succ i => simp only [Fin.cons_succ]

private theorem rowLift_scalar_shift (m : ℕ) (t : ℝ≥0) (x : Fin (m + 1) → ℝ)
    (p : C(Iic t, EuclideanSpace ℝ (Fin m))) (w : C(Iic t, ℝ)) (c : ℝ) :
    rowLift m t x p (w + ContinuousMap.const _ c) = rowLift m t x p w := by
  have hd : rowDrive m t x p (w + ContinuousMap.const _ c) = rowDrive m t x p w := by
    funext j
    cases j using Fin.lastCases with
    | last =>
      apply ContinuousMap.ext
      intro u
      simp only [rowDrive, Fin.snoc_last, ContinuousMap.add_apply, ContinuousMap.sub_apply,
        ContinuousMap.const_apply]
      ring
    | cast i => simp only [rowDrive, Fin.snoc_castSucc]
  apply ContinuousMap.ext
  intro u
  funext j
  change rowCoordinates m t (rowDrive m t x p (w + ContinuousMap.const _ c))
    (rowLower m t p) j u = rowCoordinates m t (rowDrive m t x p w) (rowLower m t p) j u
  rw [hd]

private theorem rowLift_prefix (m : ℕ) (s q : ℝ≥0) (x : Fin (m + 1) → ℝ)
    (p : C(Iic (s + q), EuclideanSpace ℝ (Fin m))) (w : C(Iic (s + q), ℝ)) :
    rowPrefix s q (rowLift m (s + q) x p w) =
      rowLift m s x (rowPrefix s q p) (rowPrefix s q w) := by
  have hd : rowDrive m s x (rowPrefix s q p) (rowPrefix s q w) =
      fun j => rowPrefix s q (rowDrive m (s + q) x p w j) := by
    funext j
    apply ContinuousMap.ext
    intro u
    cases j using Fin.lastCases with
    | last =>
      simp only [rowDrive, Fin.snoc_last, rowPrefix, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, ContinuousMap.add_apply, ContinuousMap.sub_apply,
        ContinuousMap.const_apply]
    | cast i =>
      simp only [rowDrive, Fin.snoc_castSucc, rowLower, rowPrefix, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, ContinuousMap.add_apply, ContinuousMap.sub_apply,
        ContinuousMap.const_apply]
  have hp : rowLower m s (rowPrefix s q p) =
      fun i => rowPrefix s q (rowLower m (s + q) p i) := by
    funext i
    apply ContinuousMap.ext
    intro u
    rfl
  apply ContinuousMap.ext
  intro u
  funext j
  symm
  change rowCoordinates m s (rowDrive m s x (rowPrefix s q p) (rowPrefix s q w))
    (rowLower m s (rowPrefix s q p)) j u = _
  rw [hd, hp, rowCoordinates_prefix]
  rfl

private theorem rowLift_tail (m : ℕ) (s q : ℝ≥0) (x : Fin (m + 1) → ℝ)
    (p : C(Iic (s + q), EuclideanSpace ℝ (Fin m))) (w : C(Iic (s + q), ℝ)) :
    let r : Iic (s + q) := ⟨s, (show s ≤ s + q from le_self_add)⟩
    rowTail s q (rowLift m (s + q) x p w) =
      rowLift m q (rowLift m (s + q) x p w r) (rowTail s q p) (rowTail s q w) := by
  intro r
  let X := rowCoordinates m (s + q) (rowDrive m (s + q) x p w) (rowLower m (s + q) p)
  have hd : rowDrive m q (rowLift m (s + q) x p w r) (rowTail s q p) (rowTail s q w) =
      fun j => rowTail s q (rowDrive m (s + q) x p w j) +
        ContinuousMap.const _ (X j r - rowDrive m (s + q) x p w j r) := by
    funext j
    apply ContinuousMap.ext
    intro u
    cases j using Fin.lastCases with
    | last =>
      simp only [rowDrive, Fin.snoc_last, rowTail, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, ContinuousMap.add_apply, ContinuousMap.sub_apply,
        ContinuousMap.const_apply]
      change X (Fin.last m) r + (w _ - w _) = _
      dsimp only [r]
      ring_nf
    | cast i =>
      simp only [rowDrive, Fin.snoc_castSucc, rowLower, rowTail, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, ContinuousMap.add_apply, ContinuousMap.sub_apply,
        ContinuousMap.const_apply]
      change X i.castSucc r + (p _ i - p _ i) = _
      dsimp only [r]
      ring_nf
  have hp : rowLower m q (rowTail s q p) =
      fun i => rowTail s q (rowLower m (s + q) p i) := by
    funext i
    apply ContinuousMap.ext
    intro u
    rfl
  apply ContinuousMap.ext
  intro u
  funext j
  symm
  change rowCoordinates m q (rowDrive m q (rowLift m (s + q) x p w r)
    (rowTail s q p) (rowTail s q w)) (rowLower m q (rowTail s q p)) j u = _
  rw [hd, hp, rowCoordinates_tail]
  rfl

/-- O'Connell, Section 8: the finite-start triangular integral equations have
one jointly continuous family of solution maps, coherent under literal prefix
restriction and restart, including zero elapsed times. -/
theorem exists_toda_row_lift_path (n : ℕ) :
    let U := TodaState (n + 1)
    let A := fun t : ℝ≥0 => C(Iic t, EuclideanSpace ℝ (Fin (n + 1)))
    let B := fun t : ℝ≥0 => C(Iic t, ℝ)
    ∃ F : (t : ℝ≥0) → U → A t → B t → C(Iic t, U),
      (∀ t, Continuous (fun z : U × A t × B t => F t z.1 z.2.1 z.2.2)) ∧
      (∀ t x p w, F t x p w ⟨0, t.2⟩ = x) ∧
      (∀ t x p w c, F t x p (w + ContinuousMap.const _ c) = F t x p w) ∧
      (∀ t x p w (u : Iic t) (j : Fin (n + 2)),
        let D := fun v : Iic t => Fin.snoc (α := fun _ => ℝ)
          (fun i => p v i - p ⟨0, t.2⟩ i) (w v - w ⟨0, t.2⟩)
        let b := fun (v : Iic t) (i : Fin (n + 1)) =>
          Real.exp (F t x p w v i.succ - p v i)
        let d := fun v : Iic t => Fin.snoc (α := fun _ => ℝ) (b v) 0 -
          Fin.cons (α := fun _ => ℝ) 0 (b v)
        Integrable (fun v : Iic u.1 => d ⟨v.1, v.2.trans u.2⟩ j)
          (occupationTimeMeasure u.1) ∧
        F t x p w u j = x j + D u j +
          ∫ v : Iic u.1, d ⟨v.1, v.2.trans u.2⟩ j ∂occupationTimeMeasure u.1) ∧
      ∀ (s q : ℝ≥0) (x : U) (p : A (s + q)) (w : B (s + q)),
        let pre : C(Iic s, Iic (s + q)) :=
          ⟨fun u => ⟨u.1, u.2.trans (show s ≤ s + q from le_self_add)⟩,
            continuous_subtype_val.subtype_mk _⟩
        let tail : C(Iic q, Iic (s + q)) :=
          ⟨fun u => ⟨s + u.1, add_le_add (le_refl s) u.2⟩,
            (continuous_const.add continuous_subtype_val).subtype_mk _⟩
        (F (s + q) x p w).comp pre = F s x (p.comp pre) (w.comp pre) ∧
        (F (s + q) x p w).comp tail =
          F q (F (s + q) x p w ⟨s, (show s ≤ s + q from le_self_add)⟩)
            (p.comp tail) (w.comp tail) := by
  refine ⟨rowLift (n + 1), continuous_rowLift (n + 1), rowLift_zero (n + 1),
    rowLift_scalar_shift (n + 1), ?_, ?_⟩
  · intro t x p w u j D b d
    have h := rowCoordinates_integral (n + 1) t (rowDrive (n + 1) t x p w)
      (rowLower (n + 1) t p) j u
    dsimp only at h
    simp only [ContinuousMap.sub_apply, row_snoc_eval, row_cons_eval,
      ContinuousMap.coe_mk, rowLower] at h
    have hd : rowDrive (n + 1) t x p w j u = x j + D u j := by
      cases j using Fin.lastCases with
      | last =>
        simp only [rowDrive, Fin.snoc_last, ContinuousMap.add_apply, ContinuousMap.sub_apply,
          ContinuousMap.const_apply, D]
      | cast i =>
        simp only [rowDrive, Fin.snoc_castSucc, ContinuousMap.add_apply, ContinuousMap.sub_apply,
          ContinuousMap.const_apply, rowLower, ContinuousMap.coe_mk, D]
    rw [hd] at h
    exact h
  · intro s q x p w pre tail
    exact ⟨rowLift_prefix (n + 1) s q x p w, rowLift_tail (n + 1) s q x p w⟩

/-- O'Connell, Section 8: the integral equations and their initial condition,
obtained from the coherent finite-start row construction. -/
theorem exists_toda_row_lift_integral_solution (n : ℕ) :
    let U := TodaState (n + 1)
    let A := fun t : ℝ≥0 => C(Iic t, EuclideanSpace ℝ (Fin (n + 1)))
    let B := fun t : ℝ≥0 => C(Iic t, ℝ)
    ∃ F : (t : ℝ≥0) → U → A t → B t → C(Iic t, U),
      (∀ t, Continuous (fun z : U × A t × B t => F t z.1 z.2.1 z.2.2)) ∧
      (∀ t x p w, F t x p w ⟨0, t.2⟩ = x) ∧
      (∀ t x p w c, F t x p (w + ContinuousMap.const _ c) = F t x p w) ∧
      ∀ t x p w (u : Iic t) (j : Fin (n + 2)),
        let D := fun v : Iic t => Fin.snoc (α := fun _ => ℝ)
          (fun i => p v i - p ⟨0, t.2⟩ i) (w v - w ⟨0, t.2⟩)
        let b := fun (v : Iic t) (i : Fin (n + 1)) =>
          Real.exp (F t x p w v i.succ - p v i)
        let d := fun v : Iic t => Fin.snoc (α := fun _ => ℝ) (b v) 0 -
          Fin.cons (α := fun _ => ℝ) 0 (b v)
        Integrable (fun v : Iic u.1 => d ⟨v.1, v.2.trans u.2⟩ j)
          (occupationTimeMeasure u.1) ∧
        F t x p w u j = x j + D u j +
          ∫ v : Iic u.1, d ⟨v.1, v.2.trans u.2⟩ j ∂occupationTimeMeasure u.1 := by
  obtain ⟨F, hc, hz, hs, hi, _⟩ := exists_toda_row_lift_path n
  exact ⟨F, hc, hz, hs, hi⟩

end PathLaws.Polymer.OCY
