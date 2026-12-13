module

public import PathLaws.Polymer.OCY.TodaRowLiftScalarSmoothness

@[expose] public section

/-! # Scalar Toda derivative estimates -/

open MeasureTheory Set
open scoped NNReal Topology

namespace PathLaws.Polymer.OCY.RowLiftAux

/-- The exponential formula and normalized mass use `rowPrimitive_occupation`,
`rowFactor_pos`, and the definition `rowScalar` from `TodaRowLiftScalar`. -/
theorem rowScalar_weight_mass (t : ℝ≥0) (a p : C(Iic t, ℝ)) (u : Iic t) :
    Integrable (fun v : Iic u.1 =>
      Real.exp (a ⟨v.1, v.2.trans u.2⟩ - p ⟨v.1, v.2.trans u.2⟩) /
        rowFactor t a p u) (occupationTimeMeasure u.1) ∧
    0 ≤ (∫ v : Iic u.1,
      Real.exp (a ⟨v.1, v.2.trans u.2⟩ - p ⟨v.1, v.2.trans u.2⟩) /
        rowFactor t a p u ∂occupationTimeMeasure u.1) ∧
    (∫ v : Iic u.1,
      Real.exp (a ⟨v.1, v.2.trans u.2⟩ - p ⟨v.1, v.2.trans u.2⟩) /
        rowFactor t a p u ∂occupationTimeMeasure u.1) ≤ 1 := by
  let f : C(Iic t, ℝ) := ⟨fun v => Real.exp (a v - p v), by fun_prop⟩
  have hf := rowPrimitive_occupation t f u
  have hp : 0 < rowFactor t a p u := rowFactor_pos t a p u
  have hn : 0 ≤ rowPrimitive t f u := by
    rw [hf.2]
    exact integral_nonneg fun v => (Real.exp_pos _).le
  -- The primitive is the exponential mass, and the denominator adds one.
  have hfactor : rowFactor t a p u = 1 + rowPrimitive t f u := rfl
  refine ⟨hf.1.div_const _, ?_, ?_⟩
  · exact integral_nonneg fun v => div_nonneg (Real.exp_pos _).le hp.le
  · rw [integral_div]
    change (∫ v : Iic u.1, f ⟨v.1, v.2.trans u.2⟩ ∂occupationTimeMeasure u.1) /
      rowFactor t a p u ≤ 1
    rw [← hf.2, hfactor]
    exact (div_le_one (by linarith : 0 < 1 + rowPrimitive t f u)).2 (by linarith)


/-- The affine direction derivative follows from `rowPrimitiveCLM` in
`TodaRowLiftScalarSmoothness`, together with Mathlib's `hasFDerivAt_exp`,
`ContinuousMap.evalCLM`, and the chain rule. -/
theorem hasDerivAt_rowFactor_affine (t : ℝ≥0) (a p h k : C(Iic t, ℝ)) (u : Iic t) (x : ℝ) :
    HasDerivAt (fun x : ℝ => rowFactor t (a + x • h) (p + x • k) u)
      (rowPrimitive t
        (⟨fun v => Real.exp ((a + x • h) v - (p + x • k) v) * (h - k) v,
          by fun_prop⟩ : C(Iic t, ℝ)) u) x := by
  -- The affine input difference has fixed direction h - k.
  let q : ℝ → C(Iic t, ℝ) := fun y => (a + y • h) - (p + y • k)
  have hq : HasDerivAt q (h - k) x :=
    by
      simpa only [one_smul, Pi.sub_apply, Pi.sub_def, id_eq, q] using ((((hasDerivAt_id x).smul_const h).const_add a).sub
        (((hasDerivAt_id x).smul_const k).const_add p))
  -- Evaluation identifies the Banach exponential with the pointwise exponential.
  have hE (y : ℝ) : NormedSpace.exp (q y) =
      (⟨fun v => Real.exp ((a + y • h) v - (p + y • k) v), by fun_prop⟩ : C(Iic t, ℝ)) := by
    ext v
    change NormedSpace.exp (q y) v = Real.exp (q y v)
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℝ v)
      (continuous_eval_const v) (q y)
  -- Differentiate the exponential, primitive, and evaluation in succession.
  have he := (hasFDerivAt_exp (𝕂 := ℝ) (x := q x)).comp_hasDerivAt x hq
  have hp := (rowPrimitiveCLM t).hasFDerivAt.comp_hasDerivAt x he
  have hv := (ContinuousMap.evalCLM ℝ u).hasFDerivAt.comp_hasDerivAt x hp
  change HasDerivAt (fun y => rowPrimitive t (NormedSpace.exp (q y)) u)
    (rowPrimitive t (NormedSpace.exp (q x) * (h - k)) u) x at hv
  have heq : (fun y : ℝ => rowFactor t (a + y • h) (p + y • k) u) =
      (fun y => 1 + (rowPrimitive t (NormedSpace.exp (q y))) u) := by
    funext y
    change 1 + rowPrimitive t _ u = 1 + rowPrimitive t (NormedSpace.exp (q y)) u
    rw [hE]
  have hnum : (rowPrimitive t (NormedSpace.exp (q x) * (h - k))) u =
      rowPrimitive t (⟨fun v => Real.exp ((a + x • h) v - (p + x • k) v) * (h - k) v,
          by fun_prop⟩ : C(Iic t, ℝ)) u := by
    rw [hE]
    rfl
  rw [heq, ← hnum]
  exact hv.const_add 1


/-- The logarithmic derivative uses `hasDerivAt_rowFactor_affine` and
`rowFactor_pos`; the scalar formula is the definition `rowScalar` in
`TodaRowLiftScalar`. -/
theorem hasDerivAt_rowScalar_affine_primitive (t : ℝ≥0) (a p h k : C(Iic t, ℝ)) (u : Iic t) (x : ℝ) :
    HasDerivAt (fun x : ℝ => rowScalar t (a + x • h) (p + x • k) u)
      (h u - rowPrimitive t
        (⟨fun v => Real.exp ((a + x • h) v - (p + x • k) v) * (h - k) v,
          by fun_prop⟩ : C(Iic t, ℝ)) u / rowFactor t (a + x • h) (p + x • k) u) x := by
  -- Positivity permits logarithmic differentiation of the factor.
  have hf := hasDerivAt_rowFactor_affine t a p h k u x
  have hl := hf.log (rowFactor_pos t (a + x • h) (p + x • k) u).ne'
  have ha := (ContinuousMap.evalCLM ℝ u).hasFDerivAt.comp_hasDerivAt x
    (((hasDerivAt_id x).smul_const h).const_add a)
  simp only [one_smul] at ha
  change HasDerivAt (fun y : ℝ => (a + y • h) u) (h u) x at ha
  exact ha.sub hl

/-- The integral representation uses `rowPrimitive_occupation` and
`hasDerivAt_rowScalar_affine_primitive`, with normalization by `rowFactor`. -/
theorem hasDerivAt_rowScalar_affine (t : ℝ≥0) (a p h k : C(Iic t, ℝ))
    (u : Iic t) (x : ℝ) :
    Integrable (fun v : Iic u.1 =>
      (Real.exp ((a + x • h) ⟨v.1, v.2.trans u.2⟩ -
        (p + x • k) ⟨v.1, v.2.trans u.2⟩) * (h - k) ⟨v.1, v.2.trans u.2⟩) /
          rowFactor t (a + x • h) (p + x • k) u) (occupationTimeMeasure u.1) ∧
    HasDerivAt (fun y : ℝ => rowScalar t (a + y • h) (p + y • k) u)
      (h u - ∫ v : Iic u.1,
        (Real.exp ((a + x • h) ⟨v.1, v.2.trans u.2⟩ -
          (p + x • k) ⟨v.1, v.2.trans u.2⟩) * (h - k) ⟨v.1, v.2.trans u.2⟩) /
            rowFactor t (a + x • h) (p + x • k) u ∂occupationTimeMeasure u.1) x := by
  let f : C(Iic t, ℝ) := ⟨fun v =>
    Real.exp ((a + x • h) v - (p + x • k) v) * (h - k) v, by fun_prop⟩
  -- Transfer the primitive to the literal occupation integral with integrability.
  have hf := rowPrimitive_occupation t f u
  refine ⟨hf.1.div_const _, ?_⟩
  change HasDerivAt _ (h u - ∫ v : Iic u.1,
    f ⟨v.1, v.2.trans u.2⟩ / rowFactor t (a + x • h) (p + x • k) u
      ∂occupationTimeMeasure u.1) x
  rw [integral_div, ← hf.2]
  exact hasDerivAt_rowScalar_affine_primitive t a p h k u x


/-- The weighted direction estimate uses `rowPrimitive_occupation`,
`rowScalar_weight_mass`, and `rowFactor_pos` from the scalar interfaces. -/
theorem rowScalar_weighted_direction_bound (t : ℝ≥0) (a p d : C(Iic t, ℝ)) (u : Iic t) :
    Integrable (fun v : Iic u.1 =>
      (Real.exp (a ⟨v.1, v.2.trans u.2⟩ - p ⟨v.1, v.2.trans u.2⟩) *
        d ⟨v.1, v.2.trans u.2⟩) / rowFactor t a p u) (occupationTimeMeasure u.1) ∧
    |∫ v : Iic u.1, (Real.exp (a ⟨v.1, (show v.1 ≤ t from v.2.trans u.2)⟩ - p ⟨v.1, (show v.1 ≤ t from v.2.trans u.2)⟩) *
        d ⟨v.1, (show v.1 ≤ t from v.2.trans u.2)⟩) / rowFactor t a p u ∂occupationTimeMeasure u.1| ≤ ‖d‖ := by
  let f : C(Iic t, ℝ) := ⟨fun v => Real.exp (a v - p v) * d v, by fun_prop⟩
  let w : Iic u.1 → ℝ := fun v => Real.exp (a ⟨v.1, (show v.1 ≤ t from v.2.trans u.2)⟩ - p ⟨v.1, (show v.1 ≤ t from v.2.trans u.2)⟩) / rowFactor t a p u
  let g : Iic u.1 → ℝ := fun v => f ⟨v.1, (show v.1 ≤ t from v.2.trans u.2)⟩ / rowFactor t a p u
  have hg : Integrable g (occupationTimeMeasure u.1) := (rowPrimitive_occupation t f u).1.div_const _
  refine ⟨hg, ?_⟩
  -- The common weight is integrable and has mass at most one.
  have hw : Integrable w (occupationTimeMeasure u.1) := (rowScalar_weight_mass t a p u).1
  have hmass : (∫ v, w v ∂occupationTimeMeasure u.1) ≤ 1 := (rowScalar_weight_mass t a p u).2.2
  -- Bound each direction value by the continuous-map supremum norm.
  have hpoint (v : Iic u.1) : |g v| ≤ ‖d‖ * w v := by
    have hp : 0 ≤ rowFactor t a p u := (rowFactor_pos t a p u).le
    have he : 0 ≤ Real.exp (a ⟨v.1, (show v.1 ≤ t from v.2.trans u.2)⟩ - p ⟨v.1, (show v.1 ≤ t from v.2.trans u.2)⟩) := (Real.exp_pos _).le
    have hd : |d ⟨v.1, (show v.1 ≤ t from v.2.trans u.2)⟩| ≤ ‖d‖ := by
      simpa only [Real.norm_eq_abs] using d.norm_coe_le_norm (⟨v.1, (show v.1 ≤ t from v.2.trans u.2)⟩ : Iic t)
    dsimp only [g, f, w, ContinuousMap.coe_mk]
    rw [abs_div, abs_mul, abs_of_nonneg he, abs_of_nonneg hp]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd he) hp).trans_eq (by ring)
  -- Integrate the pointwise estimate and use the mass bound.
  change |∫ v, g v ∂occupationTimeMeasure u.1| ≤ ‖d‖
  calc
    _ ≤ ∫ v, |g v| ∂occupationTimeMeasure u.1 := abs_integral_le_integral_abs
    _ ≤ ∫ v, ‖d‖ * w v ∂occupationTimeMeasure u.1 :=
      integral_mono_ae hg.abs (hw.const_mul _) (Filter.Eventually.of_forall hpoint)
    _ = ‖d‖ * ∫ v, w v ∂occupationTimeMeasure u.1 := integral_const_mul _ _
    _ ≤ ‖d‖ := by nlinarith [norm_nonneg d]


/-- The square-direction derivative uses `rowPrimitiveCLM` in
`TodaRowLiftScalarSmoothness`, together with Mathlib's `hasFDerivAt_exp`,
`ContinuousMap.evalCLM`, and the chain rule. -/
theorem hasDerivAt_rowFactor_numerator_affine (t : ℝ≥0) (a p h k : C(Iic t, ℝ)) (u : Iic t) (x : ℝ) :
    HasDerivAt (fun y : ℝ => rowPrimitive t
      (⟨fun v => Real.exp ((a + y • h) v - (p + y • k) v) * (h - k) v, by fun_prop⟩ : C(Iic t, ℝ)) u)
      (rowPrimitive t
        (⟨fun v => Real.exp ((a + x • h) v - (p + x • k) v) * (h - k) v ^ 2,
          by fun_prop⟩ : C(Iic t, ℝ)) u) x := by
  -- The affine input has the fixed direction h - k.
  let q : ℝ → C(Iic t, ℝ) := fun y => (a + y • h) - (p + y • k)
  have hq : HasDerivAt q (h - k) x :=
    by
      simpa only [one_smul, Pi.sub_apply, Pi.sub_def, id_eq, q] using ((((hasDerivAt_id x).smul_const h).const_add a).sub
        (((hasDerivAt_id x).smul_const k).const_add p))
  -- Identify the Banach exponential with the pointwise exponential.
  have hE (y : ℝ) : NormedSpace.exp (q y) =
      (⟨fun v => Real.exp ((a + y • h) v - (p + y • k) v), by fun_prop⟩ : C(Iic t, ℝ)) := by
    ext v
    change NormedSpace.exp (q y) v = Real.exp (q y v)
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℝ v)
      (continuous_eval_const v) (q y)
  -- Differentiate, multiply by the fixed direction, integrate, and evaluate.
  have he := (hasFDerivAt_exp (𝕂 := ℝ) (x := q x)).comp_hasDerivAt x hq
  have hp := (rowPrimitiveCLM t).hasFDerivAt.comp_hasDerivAt x (he.mul_const (h-k))
  have hv := (ContinuousMap.evalCLM ℝ u).hasFDerivAt.comp_hasDerivAt x hp
  change HasDerivAt (fun y => rowPrimitive t (NormedSpace.exp (q y) * (h-k)) u)
    (rowPrimitive t ((NormedSpace.exp (q x) * (h - k)) * (h-k)) u) x at hv
  have heq : (fun y : ℝ => rowPrimitive t
      (⟨fun v => Real.exp ((a + y • h) v - (p + y • k) v) * (h-k) v, by fun_prop⟩ : C(Iic t, ℝ)) u) =
      (fun y => rowPrimitive t (NormedSpace.exp (q y) * (h-k)) u) := by
    funext y
    rw [hE]
    rfl
  have hnum : rowPrimitive t ((NormedSpace.exp (q x) * (h-k)) * (h-k)) u =
      rowPrimitive t (⟨fun v => Real.exp ((a + x • h) v - (p + x • k) v) * (h-k) v ^ 2,
        by fun_prop⟩ : C(Iic t, ℝ)) u := by
    rw [hE]
    apply congrArg (fun z : C(Iic t, ℝ) => rowPrimitive t z u)
    ext v
    change Real.exp ((a + x • h) v - (p + x • k) v) * (h-k) v * (h-k) v = Real.exp ((a + x • h) v - (p + x • k) v) * (h-k) v ^ 2
    ring
  rw [heq, ← hnum]
  exact hv


/-- The variance derivative uses `hasDerivAt_rowFactor_numerator_affine`,
`hasDerivAt_rowFactor_affine`, `rowFactor_pos`, and
`hasDerivAt_rowScalar_affine_primitive`. -/
theorem hasDerivAt_deriv_rowScalar_affine_primitive (t : ℝ≥0) (a p h k : C(Iic t, ℝ)) (u : Iic t) (x : ℝ) :
    HasDerivAt (fun y => deriv (fun z : ℝ => rowScalar t (a + z • h) (p + z • k) u) y)
      (-(rowPrimitive t (⟨fun v => Real.exp ((a+x • h) v - (p+x • k) v) * (h-k) v ^ 2, by fun_prop⟩ : C(Iic t, ℝ)) u /
          rowFactor t (a+x • h) (p+x • k) u -
        (rowPrimitive t (⟨fun v => Real.exp ((a+x • h) v - (p+x • k) v) * (h-k) v, by fun_prop⟩ : C(Iic t, ℝ)) u /
          rowFactor t (a+x • h) (p+x • k) u) ^ 2)) x := by
  -- The quotient rule differentiates the logarithmic first derivative.
  have hn := hasDerivAt_rowFactor_numerator_affine t a p h k u x
  have hf := hasDerivAt_rowFactor_affine t a p h k u x
  have hp := (rowFactor_pos t (a+x • h) (p+x • k) u).ne'
  have hd := (hn.div hf hp).const_sub (h u)
  -- Rewrite the derivative function using the first derivative at every point.
  have heq : (fun y => deriv (fun z : ℝ => rowScalar t (a + z • h) (p + z • k) u) y) =
      (fun y => h u - rowPrimitive t
        (⟨fun v => Real.exp ((a+y • h) v - (p+y • k) v) * (h-k) v, by fun_prop⟩ : C(Iic t, ℝ)) u /
          rowFactor t (a+y • h) (p+y • k) u) := by
    funext y
    exact (hasDerivAt_rowScalar_affine_primitive t a p h k u y).deriv
  rw [heq]
  convert hd using 1
  field_simp


/-- The literal-prefix variance formula uses `rowPrimitive_occupation` for
both moments and `hasDerivAt_deriv_rowScalar_affine_primitive`. -/
theorem hasDerivAt_deriv_rowScalar_affine (t : ℝ≥0) (a p h k : C(Iic t, ℝ)) (u : Iic t) (x : ℝ) :
    Integrable (fun v : Iic u.1 =>
      (Real.exp ((a+x • h) ⟨v.1, (show v.1 ≤ t from v.2.trans u.2)⟩ - (p+x • k) ⟨v.1, (show v.1 ≤ t from v.2.trans u.2)⟩) *
        (h-k) ⟨v.1, (show v.1 ≤ t from v.2.trans u.2)⟩ ^ 2) / rowFactor t (a+x • h) (p+x • k) u)
      (occupationTimeMeasure u.1) ∧
    Integrable (fun v : Iic u.1 =>
      (Real.exp ((a+x • h) ⟨v.1, (show v.1 ≤ t from v.2.trans u.2)⟩ - (p+x • k) ⟨v.1, (show v.1 ≤ t from v.2.trans u.2)⟩) *
        (h-k) ⟨v.1, (show v.1 ≤ t from v.2.trans u.2)⟩) / rowFactor t (a+x • h) (p+x • k) u)
      (occupationTimeMeasure u.1) ∧
    HasDerivAt (fun y => deriv (fun z : ℝ => rowScalar t (a+z • h) (p+z • k) u) y)
      (-((∫ v : Iic u.1,
        (Real.exp ((a+x • h) ⟨v.1, (show v.1 ≤ t from v.2.trans u.2)⟩ -
          (p+x • k) ⟨v.1, (show v.1 ≤ t from v.2.trans u.2)⟩) *
          (h-k) ⟨v.1, (show v.1 ≤ t from v.2.trans u.2)⟩ ^ 2) /
            rowFactor t (a+x • h) (p+x • k) u ∂occupationTimeMeasure u.1) -
        (∫ v : Iic u.1,
        (Real.exp ((a+x • h) ⟨v.1, (show v.1 ≤ t from v.2.trans u.2)⟩ -
          (p+x • k) ⟨v.1, (show v.1 ≤ t from v.2.trans u.2)⟩) *
          (h-k) ⟨v.1, (show v.1 ≤ t from v.2.trans u.2)⟩) /
            rowFactor t (a+x • h) (p+x • k) u ∂occupationTimeMeasure u.1) ^ 2)) x := by
  -- Transfer both primitives to their integrable literal occupation integrals.
  let f₁ : C(Iic t, ℝ) := ⟨fun v => Real.exp ((a+x • h) v - (p+x • k) v) * (h-k) v, by fun_prop⟩
  let f₂ : C(Iic t, ℝ) := ⟨fun v => Real.exp ((a+x • h) v - (p+x • k) v) * (h-k) v ^ 2, by fun_prop⟩
  have h₁ := rowPrimitive_occupation t f₁ u
  have h₂ := rowPrimitive_occupation t f₂ u
  refine ⟨h₂.1.div_const _, h₁.1.div_const _, ?_⟩
  change HasDerivAt _ (-((∫ v : Iic u.1, f₂ ⟨v.1, (show v.1 ≤ t from v.2.trans u.2)⟩ / rowFactor t (a+x • h) (p+x • k) u ∂occupationTimeMeasure u.1) -
    (∫ v : Iic u.1, f₁ ⟨v.1, (show v.1 ≤ t from v.2.trans u.2)⟩ / rowFactor t (a+x • h) (p+x • k) u ∂occupationTimeMeasure u.1) ^ 2)) x
  rw [integral_div, integral_div, ← h₁.2, ← h₂.2]
  exact hasDerivAt_deriv_rowScalar_affine_primitive t a p h k u x


/-- The second derivative bound uses `rowScalar_weighted_direction_bound` for
the first and square-direction moments, and
`hasDerivAt_deriv_rowScalar_affine`. -/
theorem abs_deriv_deriv_rowScalar_affine_le (t : ℝ≥0) (a p h k : C(Iic t, ℝ)) (u : Iic t) (x : ℝ) :
    |deriv (fun y => deriv (fun z : ℝ => rowScalar t (a+z • h) (p+z • k) u) y) x| ≤
      2 * ‖h-k‖ ^ 2 := by
  -- Bound the first and second weighted moments by their direction norms.
  let A := a+x • h
  let P := p+x • k
  let d := h-k
  let m1 : ℝ := ∫ v : Iic u.1, (Real.exp (A ⟨v.1, (show v.1 ≤ t from v.2.trans u.2)⟩ - P ⟨v.1, (show v.1 ≤ t from v.2.trans u.2)⟩) * d ⟨v.1, (show v.1 ≤ t from v.2.trans u.2)⟩) / rowFactor t A P u ∂occupationTimeMeasure u.1
  let m2 : ℝ := ∫ v : Iic u.1, (Real.exp (A ⟨v.1, (show v.1 ≤ t from v.2.trans u.2)⟩ - P ⟨v.1, (show v.1 ≤ t from v.2.trans u.2)⟩) * d ⟨v.1, (show v.1 ≤ t from v.2.trans u.2)⟩ ^ 2) / rowFactor t A P u ∂occupationTimeMeasure u.1
  have hI : |m1| ≤ ‖d‖ := (rowScalar_weighted_direction_bound t A P d u).2
  have hJ' := (rowScalar_weighted_direction_bound t A P (d*d) u).2
  have hJ : |m2| ≤ ‖d‖ ^ 2 := by
    have hm : ‖d*d‖ ≤ ‖d‖ ^ 2 := by simpa only [pow_two] using norm_mul_le d d
    apply le_trans _ hm
    simpa only  [m2, ContinuousMap.mul_apply, pow_two] using hJ'
  -- Insert the variance formula and bound its two terms separately.
  have he : deriv (fun y => deriv (fun z : ℝ => rowScalar t (a+z • h) (p+z • k) u) y) x = -(m2-m1^2) :=
    (hasDerivAt_deriv_rowScalar_affine t a p h k u x).2.2.deriv
  rw [he, abs_neg]
  have hb := abs_sub m2 (m1^2)
  have hi2 : m1^2 ≤ ‖d‖^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg m1) (norm_nonneg d)).2 hI
  rw [abs_of_nonneg (sq_nonneg m1)] at hb
  dsimp only [d] at *
  nlinarith


/-- The first derivative bound uses `hasDerivAt_rowScalar_affine` and
`rowScalar_weighted_direction_bound`. -/
theorem abs_deriv_rowScalar_affine_le (t : ℝ≥0) (a p h k : C(Iic t, ℝ)) (u : Iic t) (x : ℝ) :
    |deriv (fun y : ℝ => rowScalar t (a+y • h) (p+y • k) u) x| ≤ ‖h‖ + ‖h-k‖ := by
  -- Combine the free-path evaluation bound with the weighted correction bound.
  have hd := (hasDerivAt_rowScalar_affine t a p h k u x).2.deriv
  have hb := (rowScalar_weighted_direction_bound t (a+x • h) (p+x • k) (h-k) u).2
  have hh : |h u| ≤ ‖h‖ := by simpa only [Real.norm_eq_abs] using h.norm_coe_le_norm u
  rw [hd]
  exact (abs_sub _ _).trans (add_le_add hh hb)

end PathLaws.Polymer.OCY.RowLiftAux
