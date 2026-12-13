module

public import PathLaws.Polymer.OCY.TodaRowLiftIdentification
public import PathLaws.Polymer.OCY.TodaRowLiftPathSmoothness
public import PathLaws.Polymer.OCY.TodaRowLiftDirectionalBounds
public import PathLaws.Polymer.OCY.TodaRowLiftKillingDerivativeBounds
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

/-! # Spatial derivatives of the finite-start Toda transition -/

open Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY
/-- The chosen path in `exists_finite_start_toda_row_lift_transition` has the
endpoint directional bounds of `rowLift_initial_affine_derivative_bounds`, by
`chosen_toda_row_lift_eq`. -/
theorem chosen_toda_row_lift_initial_affine_derivative_bounds (n : ℕ) (t : ℝ≥0)
    (x H : Fin (n + 2) → ℝ) (p : C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
    (v : EuclideanSpace ℝ (Fin (n + 1))) (w : C(Iic t, ℝ))
    (D : ℝ) (hD : 0 ≤ D) (hedge : ∀ i : Fin (n + 1), |H i.succ - v i| ≤ D)
    (j : Fin (n + 2)) :
    |deriv (fun y : ℝ => Classical.choose (exists_toda_row_lift_path n) t (x + y • H)
      (p + y • ContinuousMap.const (Iic t) v) w ⟨t, le_rfl⟩ j) 0| ≤
        ‖fun i : Fin (n + 2) => ContinuousMap.const (Iic t) (H i)‖ + 2 * (((n + 1 : ℕ) : ℝ)) * D ∧
    |deriv (fun y : ℝ => deriv (fun z : ℝ =>
      Classical.choose (exists_toda_row_lift_path n) t (x + z • H)
        (p + z • ContinuousMap.const (Iic t) v) w ⟨t, le_rfl⟩ j) y) 0| ≤
        4 * (((n + 1 : ℕ) : ℝ) * D) ^ 2 := by
  -- Identify the actual chosen endpoint with the explicit row for every parameter.
  have heq : (fun y : ℝ => Classical.choose (exists_toda_row_lift_path n) t (x + y • H)
      (p + y • ContinuousMap.const (Iic t) v) w ⟨t, le_rfl⟩ j) =
      (fun y : ℝ => rowLift (n + 1) t (x + y • H)
        (p + y • ContinuousMap.const (Iic t) v) w ⟨t, le_rfl⟩ j) := by
    funext y
    exact congrFun (chosen_toda_row_lift_eq n t _ _ _ _) j
  -- Apply the uniform directional estimates for the explicit endpoint.
  rw [heq]
  exact rowLift_initial_affine_derivative_bounds (n + 1) t x H p v w D hD hedge j
/-- Polarization turns the diagonal estimates in
`rowLift_initial_affine_derivative_bounds` into an operator-norm estimate for
a symmetric real-valued second differential. -/
theorem symmetric_operator_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hs : ∀ h k, B h k = B k h)
    (hd : ∀ h, |B h h| ≤ C * ‖h‖ ^ 2) : ‖B‖ ≤ 2 * C := by
  -- Restrict both operator norms to unit vectors.
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro h hh
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro k hk
  have hp : ‖h + k‖ ≤ 2 := by
    calc
      ‖h + k‖ ≤ ‖h‖ + ‖k‖ := norm_add_le _ _
      _ = 2 := by rw [hh, hk]; norm_num
  have hm : ‖h - k‖ ≤ 2 := by
    calc
      ‖h - k‖ ≤ ‖h‖ + ‖k‖ := norm_sub_le _ _
      _ = 2 := by rw [hh, hk]; norm_num
  have hp2 : ‖h + k‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by nlinarith [norm_nonneg (h + k)]
  have hm2 : ‖h - k‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by nlinarith [norm_nonneg (h - k)]
  have hplus : |B (h + k) (h + k)| ≤ 4 * C := by
    calc
      _ ≤ C * ‖h + k‖ ^ 2 := hd _
      _ ≤ C * 2 ^ 2 := mul_le_mul_of_nonneg_left hp2 hC
      _ = 4 * C := by ring
  have hminus : |B (h - k) (h - k)| ≤ 4 * C := by
    calc
      _ ≤ C * ‖h - k‖ ^ 2 := hd _
      _ ≤ C * 2 ^ 2 := mul_le_mul_of_nonneg_left hm2 hC
      _ = 4 * C := by ring
  -- Polarization expresses the mixed value through the two diagonal values.
  have heq : B (h + k) (h + k) - B (h - k) (h - k) = 4 * B h k := by
    simp only [map_add, map_sub, add_apply,
      sub_apply, hs k h]
    ring
  rw [Real.norm_eq_abs]
  have ha := (abs_le.mp hplus)
  have hb := (abs_le.mp hminus)
  apply abs_le.mpr
  constructor <;> nlinarith only [ha.1, ha.2, hb.1, hb.2, heq]

/-- The affine diagonal derivatives used in `rowLift_initial_affine_derivative_bounds`
control the Hessian operator of a twice continuously differentiable scalar map. -/
theorem hessian_operator_bound_of_affine (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → ℝ) (hf : ContDiff ℝ 2 f) (x : E)
    (C : ℝ) (hC : 0 ≤ C)
    (hd : ∀ h, |deriv (fun a : ℝ => deriv (fun b : ℝ => f (x + b • h)) a) 0|
      ≤ C * ‖h‖ ^ 2) : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ 2 * C := by
  -- The first line derivative is the spatial differential applied to its direction.
  have hline (h : E) : (fun a : ℝ => deriv (fun b : ℝ => f (x + b • h)) a) =
      fun a => fderiv ℝ f (x + a • h) h := by
    funext a
    exact ((hf.differentiable (by norm_num) (x + a • h))).deriv_comp_add_smul
  -- Differentiating once more identifies the diagonal with the Hessian.
  have hdiag (h : E) : deriv (fun a : ℝ => deriv (fun b : ℝ => f (x + b • h)) a) 0 =
      fderiv ℝ (fderiv ℝ f) x h h := by
    rw [hline]
    have hc : ContDiff ℝ 1 (fun y => fderiv ℝ f y h) :=
      (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hl := (hc.differentiable (by norm_num) (x + (0 : ℝ) • h)).deriv_comp_add_smul
    simpa only [zero_smul, add_zero] using hl.trans (by
      simp only [zero_smul, add_zero]
      rw [fderiv_clm_apply ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)
        (differentiableAt_const h)]
      simp only [add_apply, ContinuousLinearMap.comp_apply, fderiv_const_apply,
        zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply])
  -- Smoothness gives symmetry, and polarization yields the operator bound.
  apply symmetric_operator_bound _ C hC
  · exact (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  · intro h
    rw [← hdiag]
    exact hd h

/-- The chosen path in `exists_finite_start_toda_row_lift_transition` is jointly
smooth in the upper start and both compact-prefix drivers, by
`chosen_toda_row_lift_eq` and `contDiff_rowLift`. -/
theorem contDiff_chosen_toda_row_lift (n : ℕ) (t : ℝ≥0) (k : WithTop ℕ∞) :
    ContDiff ℝ k (fun z : (Fin (n + 2) → ℝ) ×
      C(Iic t, EuclideanSpace ℝ (Fin (n + 1))) × C(Iic t, ℝ) =>
        Classical.choose (exists_toda_row_lift_path n) t z.1 z.2.1 z.2.2) := by
  -- The pointwise identification gives equality in the continuous-path space.
  have heq : (fun z : (Fin (n + 2) → ℝ) ×
      C(Iic t, EuclideanSpace ℝ (Fin (n + 1))) × C(Iic t, ℝ) =>
        Classical.choose (exists_toda_row_lift_path n) t z.1 z.2.1 z.2.2) =
      (fun z => rowLift (n + 1) t z.1 z.2.1 z.2.2) := by
    funext z
    apply ContinuousMap.ext
    intro u
    exact chosen_toda_row_lift_eq n t z.1 z.2.1 z.2.2 u
  -- Transfer joint smoothness from the explicit row construction.
  rw [heq]
  exact contDiff_rowLift (n + 1) t k
/-- The joint endpoint map of O'Connell, Section 8 is smooth in both initial
rows, by `contDiff_chosen_toda_row_lift`; the lower endpoint is affine. -/
theorem contDiff_chosen_toda_joint_endpoint (n : ℕ) (t : ℝ≥0)
    (k : WithTop ℕ∞) (p : C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
    (w : C(Iic t, ℝ)) :
    ContDiff ℝ k (fun z : TodaState (n + 1) × TodaState n =>
      (Classical.choose (exists_toda_row_lift_path n) t z.1
        (p + ContinuousMap.const (Iic t) (WithLp.toLp 2 z.2)) w ⟨t, le_rfl⟩,
        fun i => z.2 i + p ⟨t, le_rfl⟩ i)) := by
  -- Translation of the lower prefix is a continuous affine map of its start.
  have hp : ContDiff ℝ k (fun z : TodaState (n + 1) × TodaState n =>
      p + ContinuousMap.const (Iic t) (WithLp.toLp 2 z.2)) :=
    contDiff_const.add ((ContinuousLinearMap.const ℝ (Iic t)).contDiff.comp
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) => ℝ)).symm.contDiff.comp
        contDiff_snd))
  -- Compose the chosen smooth path with that prefix and evaluate at the horizon.
  have hu : ContDiff ℝ k (fun z : TodaState (n + 1) × TodaState n =>
      Classical.choose (exists_toda_row_lift_path n) t z.1
        (p + ContinuousMap.const (Iic t) (WithLp.toLp 2 z.2)) w ⟨t, le_rfl⟩) :=
    (ContinuousMap.evalCLM ℝ (⟨t, le_rfl⟩ : Iic t) : C(Iic t, TodaState (n + 1)) →L[ℝ] TodaState (n + 1)).contDiff.comp
      ((contDiff_chosen_toda_row_lift n t k).comp
        (contDiff_fst.prodMk (hp.prodMk (contDiff_const (c := w)))))
  -- The lower terminal coordinates depend affinely on their initial values.
  exact hu.prodMk (contDiff_pi.mpr fun i =>
    ((contDiff_apply ℝ ℝ i).comp contDiff_snd).add contDiff_const)
/-- The killing factor in O'Connell, Section 8 has uniformly bounded first
and second affine derivatives, by `hasDerivAt_row_lift_killing_factor_bounds`.
The occupation formula retains its interval integrability certificate. -/
theorem toda_killing_affine_derivative_bounds (n : ℕ) (t : ℝ≥0)
    (y h : TodaState n) (v : InputPaths n) :
    let A := fun a : ℝ => ∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
      Real.exp (((y + a • h) i.succ + v i.succ r.toNNReal) -
        ((y + a • h) i.castSucc + v i.castSucc r.toNNReal))
    (∀ a : ℝ, IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
      Real.exp (((y + a • h) i.succ + v i.succ r.toNNReal) -
        ((y + a • h) i.castSucc + v i.castSucc r.toNNReal)))
          MeasureTheory.volume 0 (t : ℝ)) ∧
    |deriv (fun a => Real.exp (-(A a))) 0| ≤ 2 * ‖h‖ ∧
    |deriv (fun a => deriv (fun b => Real.exp (-(A b))) a) 0| ≤ 20 * ‖h‖ ^ 2 := by
  intro A
  -- Identify the first derivative at every point with the accepted formula.
  let D := fun a : ℝ => ∑ i : Fin n,
    (∫ r : ℝ in 0..(t : ℝ), Real.exp ((y i.succ + v i.succ r.toNNReal) -
      (y i.castSucc + v i.castSucc r.toNNReal))) *
        Real.exp (a * (h i.succ - h i.castSucc)) * (h i.succ - h i.castSucc)
  have hd (a : ℝ) : deriv (fun b => Real.exp (-(A b))) a =
      -Real.exp (-(A a)) * D a :=
    (hasDerivAt_row_lift_killing_factor_bounds n t y h v a).2.2.1.deriv
  have hc := hasDerivAt_row_lift_killing_factor_bounds n t y h v 0
  refine ⟨hc.2.1, ?_, ?_⟩
  · -- The first accepted bound is already uniform over the driving path.
    rw [hd]
    exact hc.2.2.2.2.1
  · -- Differentiate the identified first derivative and use the second bound.
    simp_rw [hd]
    rw [hc.2.2.2.1.deriv]
    exact hc.2.2.2.2.2
/-- The killing factor of O'Connell, Section 8 is smooth in the initial row,
using the finite-sum identity `row_lift_killing_potential_affine`. -/
theorem contDiff_toda_killing_factor (n : ℕ) (t : ℝ≥0) (v : InputPaths n)
    (k : WithTop ℕ∞) :
    (∀ y : TodaState n, IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal))) MeasureTheory.volume 0 (t : ℝ)) ∧
    ContDiff ℝ k (fun y : TodaState n => Real.exp (-(∫ r : ℝ in 0..(t : ℝ),
      ∑ i : Fin n, Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal))))) := by
  -- Retain integrability for every initial row.
  refine ⟨fun y => (row_lift_killing_factor_le_one n t y v).1, ?_⟩
  -- The affine potential formula expresses the integral as a finite smooth sum.
  have heq (y : TodaState n) :
      (∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((y i.succ + v i.succ r.toNNReal) -
          (y i.castSucc + v i.castSucc r.toNNReal))) =
      ∑ i : Fin n, (∫ r : ℝ in 0..(t : ℝ),
        Real.exp (v i.succ r.toNNReal - v i.castSucc r.toNNReal)) *
          Real.exp (y i.succ - y i.castSucc) := by
    simpa only [zero_add, one_smul, Pi.zero_apply, one_mul] using
      (row_lift_killing_potential_affine n t 0 y v 1).2.2
  simp_rw [heq]
  -- Coordinate evaluation, exponentiation, and finite sums preserve smoothness.
  apply ContDiff.exp
  apply ContDiff.neg
  apply ContDiff.sum
  intro i hi
  exact contDiff_const.mul (((contDiff_apply ℝ ℝ i.succ).sub
    (contDiff_apply ℝ ℝ i.castSucc)).exp)
/-- The killing factor in O'Connell, Section 8 has a uniform Hessian bound,
by `toda_killing_affine_derivative_bounds` and polarization. -/
theorem toda_killing_hessian_bound (n : ℕ) (t : ℝ≥0) (v : InputPaths n)
    (y : TodaState n) :
    IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal))) MeasureTheory.volume 0 (t : ℝ) ∧
    ‖fderiv ℝ (fderiv ℝ (fun z : TodaState n => Real.exp (-(∫ r : ℝ in 0..(t : ℝ),
      ∑ i : Fin n, Real.exp ((z i.succ + v i.succ r.toNNReal) -
        (z i.castSucc + v i.castSucc r.toNNReal)))))) y‖ ≤ 40 := by
  -- Retain the potential integrability and polarize the diagonal estimate.
  refine ⟨(row_lift_killing_factor_le_one n t y v).1, ?_⟩
  have h := hessian_operator_bound_of_affine (TodaState n)
    (fun z => Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
      Real.exp ((z i.succ + v i.succ r.toNNReal) -
        (z i.castSucc + v i.castSucc r.toNNReal)))))
    ((contDiff_toda_killing_factor n t v 2).2) y 20 (by norm_num)
    (fun h => (toda_killing_affine_derivative_bounds n t y h v).2.2)
  norm_num at h ⊢
  exact h
/-- The scalar endpoint bounds of `chosen_toda_row_lift_initial_affine_derivative_bounds`
for a joint direction in the product maximum norm. -/
theorem chosen_toda_joint_upper_affine_bounds (n : ℕ) (t : ℝ≥0)
    (x : TodaState (n + 1)) (p : C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
    (w : C(Iic t, ℝ)) (h : TodaState (n + 1) × TodaState n) (j : Fin (n + 2)) :
    |deriv (fun a : ℝ => Classical.choose (exists_toda_row_lift_path n) t
      (x + a • h.1) (p + a • ContinuousMap.const (Iic t) (WithLp.toLp 2 h.2)) w
        ⟨t, le_rfl⟩ j) 0| ≤ (1 + 4 * ((n + 1 : ℕ) : ℝ)) * ‖h‖ ∧
    |deriv (fun a : ℝ => deriv (fun b : ℝ =>
      Classical.choose (exists_toda_row_lift_path n) t (x + b • h.1)
        (p + b • ContinuousMap.const (Iic t) (WithLp.toLp 2 h.2)) w
          ⟨t, le_rfl⟩ j) a) 0| ≤ 16 * (((n + 1 : ℕ) : ℝ)) ^ 2 * ‖h‖ ^ 2 := by
  -- Both coordinates of the product direction are bounded by its maximum norm.
  have hedge (i : Fin (n + 1)) : |h.1 i.succ - (WithLp.toLp 2 h.2) i| ≤ 2 * ‖h‖ := by
    calc
      _ ≤ |h.1 i.succ| + |h.2 i| := abs_sub _ _
      _ ≤ ‖h.1‖ + ‖h.2‖ := add_le_add (norm_le_pi_norm h.1 i.succ) (norm_le_pi_norm h.2 i)
      _ ≤ ‖h‖ + ‖h‖ := add_le_add (norm_fst_le h) (norm_snd_le h)
      _ = 2 * ‖h‖ := by ring
  -- The finite family of constant paths has the same coordinate bound.
  have hc : ‖fun i : Fin (n + 2) => ContinuousMap.const (Iic t) (h.1 i)‖ ≤ ‖h‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg h)).2
    intro i
    apply (ContinuousMap.norm_le _ (norm_nonneg h)).2
    intro u
    exact (norm_le_pi_norm h.1 i).trans (norm_fst_le h)
  -- Insert the bound on edge directions into the accepted affine estimates.
  have hb := chosen_toda_row_lift_initial_affine_derivative_bounds n t x h.1 p
    (WithLp.toLp 2 h.2) w (2 * ‖h‖) (by positivity) hedge j
  constructor
  · calc
      _ ≤ ‖fun i : Fin (n + 2) => ContinuousMap.const (Iic t) (h.1 i)‖ +
          2 * ((n + 1 : ℕ) : ℝ) * (2 * ‖h‖) := hb.1
      _ ≤ (1 + 4 * ((n + 1 : ℕ) : ℝ)) * ‖h‖ := by nlinarith only [hc]
  · calc
      _ ≤ 4 * (((n + 1 : ℕ) : ℝ) * (2 * ‖h‖)) ^ 2 := hb.2
      _ = 16 * (((n + 1 : ℕ) : ℝ)) ^ 2 * ‖h‖ ^ 2 := by ring
/-- Each upper coordinate of the joint endpoint has a uniform Hessian bound,
using `chosen_toda_joint_upper_affine_bounds` and `hessian_operator_bound_of_affine`. -/
theorem chosen_toda_joint_upper_hessian_bound (n : ℕ) (t : ℝ≥0)
    (p : C(Iic t, EuclideanSpace ℝ (Fin (n + 1)))) (w : C(Iic t, ℝ))
    (z : TodaState (n + 1) × TodaState n) (j : Fin (n + 2)) :
    ‖fderiv ℝ (fderiv ℝ (fun z : TodaState (n + 1) × TodaState n =>
      Classical.choose (exists_toda_row_lift_path n) t z.1
        (p + ContinuousMap.const (Iic t) (WithLp.toLp 2 z.2)) w ⟨t, le_rfl⟩ j)) z‖ ≤
      32 * (((n + 1 : ℕ) : ℝ)) ^ 2 := by
  -- Evaluate the smooth joint endpoint in the chosen upper coordinate.
  let f := fun z : TodaState (n + 1) × TodaState n =>
    Classical.choose (exists_toda_row_lift_path n) t z.1
      (p + ContinuousMap.const (Iic t) (WithLp.toLp 2 z.2)) w ⟨t, le_rfl⟩ j
  have hf : ContDiff ℝ 2 f :=
    (contDiff_apply ℝ ℝ j).comp ((contDiff_fst).comp
      (contDiff_chosen_toda_joint_endpoint n t 2 p w))
  -- Rewrite the joint affine line as the translated driving prefix.
  have hd (h : TodaState (n + 1) × TodaState n) :
      |deriv (fun a : ℝ => deriv (fun b : ℝ => f (z + b • h)) a) 0| ≤
        (16 * (((n + 1 : ℕ) : ℝ)) ^ 2) * ‖h‖ ^ 2 := by
    have heq : (fun b : ℝ => f (z + b • h)) =
        (fun b : ℝ => Classical.choose (exists_toda_row_lift_path n) t
          (z.1 + b • h.1)
          ((p + ContinuousMap.const (Iic t) (WithLp.toLp 2 z.2)) +
            b • ContinuousMap.const (Iic t) (WithLp.toLp 2 h.2)) w ⟨t, le_rfl⟩ j) := by
      funext b
      have hp : p + ContinuousMap.const (Iic t) (WithLp.toLp 2 (z + b • h).2) =
          (p + ContinuousMap.const (Iic t) (WithLp.toLp 2 z.2)) +
            b • ContinuousMap.const (Iic t) (WithLp.toLp 2 h.2) := by
        apply ContinuousMap.ext
        intro u
        ext i
        change p u i + (z.2 i + b * h.2 i) = (p u i + z.2 i) + b * h.2 i
        ring
      change Classical.choose (exists_toda_row_lift_path n) t (z.1 + b • h.1)
        (p + ContinuousMap.const (Iic t) (WithLp.toLp 2 (z + b • h).2)) w ⟨t, le_rfl⟩ j = _
      rw [hp]
    rw [heq]
    exact (chosen_toda_joint_upper_affine_bounds n t z.1 _ w h j).2
  -- Polarization converts the diagonal estimate to an operator estimate.
  have hb := hessian_operator_bound_of_affine _ f hf z
    (16 * (((n + 1 : ℕ) : ℝ)) ^ 2) (by positivity) hd
  convert hb using 1
  ring
/-- Each upper coordinate of the joint endpoint has the uniform first differential
bound supplied by `chosen_toda_joint_upper_affine_bounds`. -/
theorem chosen_toda_joint_upper_derivative_bound (n : ℕ) (t : ℝ≥0)
    (p : C(Iic t, EuclideanSpace ℝ (Fin (n + 1)))) (w : C(Iic t, ℝ))
    (z : TodaState (n + 1) × TodaState n) (j : Fin (n + 2)) :
    ‖fderiv ℝ (fun z : TodaState (n + 1) × TodaState n =>
      Classical.choose (exists_toda_row_lift_path n) t z.1
        (p + ContinuousMap.const (Iic t) (WithLp.toLp 2 z.2)) w ⟨t, le_rfl⟩ j) z‖ ≤
      1 + 4 * (((n + 1 : ℕ) : ℝ)) := by
  let f := fun z : TodaState (n + 1) × TodaState n =>
    Classical.choose (exists_toda_row_lift_path n) t z.1
      (p + ContinuousMap.const (Iic t) (WithLp.toLp 2 z.2)) w ⟨t, le_rfl⟩ j
  -- Smoothness identifies the line derivative with the spatial differential.
  have hf : ContDiff ℝ 2 f :=
    (contDiff_apply ℝ ℝ j).comp ((contDiff_fst).comp
      (contDiff_chosen_toda_joint_endpoint n t 2 p w))
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  have hl : deriv (fun a : ℝ => f (z + a • h)) 0 = fderiv ℝ f z h := by
    simpa only [zero_smul, add_zero] using
      (hf.differentiable (by norm_num) (z + (0 : ℝ) • h)).deriv_comp_add_smul
  have heq : (fun b : ℝ => f (z + b • h)) =
      (fun b : ℝ => Classical.choose (exists_toda_row_lift_path n) t
        (z.1 + b • h.1)
        ((p + ContinuousMap.const (Iic t) (WithLp.toLp 2 z.2)) +
          b • ContinuousMap.const (Iic t) (WithLp.toLp 2 h.2)) w ⟨t, le_rfl⟩ j) := by
    funext b
    have hp : p + ContinuousMap.const (Iic t) (WithLp.toLp 2 (z + b • h).2) =
        (p + ContinuousMap.const (Iic t) (WithLp.toLp 2 z.2)) +
          b • ContinuousMap.const (Iic t) (WithLp.toLp 2 h.2) := by
      apply ContinuousMap.ext
      intro u
      ext i
      change p u i + (z.2 i + b * h.2 i) = (p u i + z.2 i) + b * h.2 i
      ring
    change Classical.choose (exists_toda_row_lift_path n) t (z.1 + b • h.1)
      (p + ContinuousMap.const (Iic t) (WithLp.toLp 2 (z + b • h).2)) w ⟨t, le_rfl⟩ j = _
    rw [hp]
  -- The accepted affine estimate bounds that line derivative in every direction.
  have hb := (chosen_toda_joint_upper_affine_bounds n t z.1
    (p + ContinuousMap.const (Iic t) (WithLp.toLp 2 z.2)) w h j).1
  rw [← heq] at hb
  rw [Real.norm_eq_abs, ← hl]
  exact hb

private theorem second_fderiv_postcomp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E → F) (hf : ContDiff ℝ 2 f) (L : F →L[ℝ] G) (x h k : E) :
    fderiv ℝ (fderiv ℝ (fun y => L (f y))) x h k =
      L (fderiv ℝ (fderiv ℝ f) x h k) := by
  -- Postcomposition by a fixed linear map commutes with the first differential.
  have heq : fderiv ℝ (fun y => L (f y)) = fun y => L.comp (fderiv ℝ f y) := by
    funext y
    exact (L.hasFDerivAt.comp y ((hf.differentiable (by norm_num) y).hasFDerivAt)).fderiv
  -- Differentiate the resulting linear postcomposition once more.
  rw [heq, fderiv_clm_comp (differentiableAt_const L)
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, fderiv_const_apply, zero_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_comp, add_zero]
/-- The upper endpoint in O'Connell, Section 8 has uniform first and second
operator bounds in the finite Pi maximum norm, by
`chosen_toda_joint_upper_derivative_bound` and `chosen_toda_joint_upper_hessian_bound`. -/
theorem chosen_toda_joint_upper_operator_bounds (n : ℕ) (t : ℝ≥0)
    (p : C(Iic t, EuclideanSpace ℝ (Fin (n + 1)))) (w : C(Iic t, ℝ))
    (z : TodaState (n + 1) × TodaState n) :
    let f := fun z : TodaState (n + 1) × TodaState n =>
      Classical.choose (exists_toda_row_lift_path n) t z.1
        (p + ContinuousMap.const (Iic t) (WithLp.toLp 2 z.2)) w ⟨t, le_rfl⟩
    ‖fderiv ℝ f z‖ ≤ 1 + 4 * (((n + 1 : ℕ) : ℝ)) ∧
      ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ 32 * (((n + 1 : ℕ) : ℝ)) ^ 2 := by
  intro f
  have hf : ContDiff ℝ 2 f := contDiff_fst.comp
    (contDiff_chosen_toda_joint_endpoint n t 2 p w)
  constructor
  · -- The norm of a finite Pi-valued differential is bounded coordinatewise.
    have hd := fderiv_pi (fun j => ((contDiff_apply ℝ ℝ j).comp hf).differentiable
      (by norm_num) z)
    change fderiv ℝ f z = ContinuousLinearMap.pi
      (fun j => fderiv ℝ (fun y => f y j) z) at hd
    rw [hd]
    exact ContinuousLinearMap.norm_pi_le_of_le
      (fun j => chosen_toda_joint_upper_derivative_bound n t p w z j) (by positivity)
  · -- Apply the scalar Hessian bounds in each coordinate and each pair of directions.
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro h
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro k
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro j
    have he := second_fderiv_postcomp f hf (ContinuousLinearMap.proj j) z h k
    change fderiv ℝ (fderiv ℝ (fun y => f y j)) z h k =
      fderiv ℝ (fderiv ℝ f) z h k j at he
    rw [← he]
    exact ((fderiv ℝ (fderiv ℝ (fun y => f y j)) z).le_opNorm₂ h k).trans
      (by gcongr; exact chosen_toda_joint_upper_hessian_bound n t p w z j)
/-- Pairing the upper endpoint bounds with the affine lower endpoint gives
uniform operator bounds for the actual joint endpoint of O'Connell, Section 8,
using `chosen_toda_joint_upper_operator_bounds`. -/
theorem chosen_toda_joint_endpoint_operator_bounds (n : ℕ) (t : ℝ≥0)
    (p : C(Iic t, EuclideanSpace ℝ (Fin (n + 1)))) (w : C(Iic t, ℝ))
    (z : TodaState (n + 1) × TodaState n) :
    let f := fun z : TodaState (n + 1) × TodaState n =>
      (Classical.choose (exists_toda_row_lift_path n) t z.1
        (p + ContinuousMap.const (Iic t) (WithLp.toLp 2 z.2)) w ⟨t, le_rfl⟩,
        fun i => z.2 i + p ⟨t, le_rfl⟩ i)
    ‖fderiv ℝ f z‖ ≤ 1 + 4 * (((n + 1 : ℕ) : ℝ)) ∧
      ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ 32 * (((n + 1 : ℕ) : ℝ)) ^ 2 := by
  intro f
  let U := TodaState (n + 1)
  let V := TodaState n
  have hf : ContDiff ℝ 2 f := contDiff_chosen_toda_joint_endpoint n t 2 p w
  have hu := chosen_toda_joint_upper_operator_bounds n t p w z
  have hl (y : U × V) : fderiv ℝ (fun y : U × V => (f y).2) y =
      ContinuousLinearMap.snd ℝ U V := by
    exact ((ContinuousLinearMap.snd ℝ U V).hasFDerivAt.add_const
      (fun i => p ⟨t, le_rfl⟩ i)).fderiv
  constructor
  · -- The product norm takes the maximum of the upper bound and the lower bound one.
    have hd := ((contDiff_fst.comp hf).differentiable (by norm_num) z).fderiv_prodMk
      ((contDiff_snd.comp hf).differentiable (by norm_num) z)
    change fderiv ℝ f z = (fderiv ℝ (fun y => (f y).1) z).prod
      (fderiv ℝ (fun y => (f y).2) z) at hd
    rw [hd,
      ContinuousLinearMap.opNorm_prod, Prod.norm_def, hl]
    exact max_le hu.1 ((ContinuousLinearMap.norm_snd_le ℝ U V).trans
      (le_add_of_nonneg_right (by positivity)))
  · -- The upper Hessian has the assembled bound; the affine lower Hessian vanishes.
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro h
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro k
    rw [Prod.norm_def]
    apply max_le
    · have he := second_fderiv_postcomp f hf (ContinuousLinearMap.fst ℝ U V) z h k
      change fderiv ℝ (fderiv ℝ (fun y => (f y).1)) z h k =
        (fderiv ℝ (fderiv ℝ f) z h k).1 at he
      rw [← he]
      exact ((fderiv ℝ (fderiv ℝ (fun y => (f y).1)) z).le_opNorm₂ h k).trans
        (by gcongr; exact hu.2)
    · have he := second_fderiv_postcomp f hf (ContinuousLinearMap.snd ℝ U V) z h k
      change fderiv ℝ (fderiv ℝ (fun y => (f y).2)) z h k =
        (fderiv ℝ (fderiv ℝ f) z h k).2 at he
      rw [← he]
      change ‖fderiv ℝ (fderiv ℝ (fun y : U × V => (f y).2)) z h k‖ ≤ _
      rw [show fderiv ℝ (fun y : U × V => (f y).2) =
        (fun _ => ContinuousLinearMap.snd ℝ U V) from funext hl]
      simp only [fderiv_const_apply, zero_apply, norm_zero]
      positivity

private theorem compact_test_two_derivative_bounds {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → ℝ) (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ z, ‖f z‖ ≤ b ∧ ‖fderiv ℝ f z‖ ≤ b ∧
      ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ b := by
  let : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  -- Differentiation preserves compact support and continuity through order two.
  have hf' : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hs' : HasCompactSupport (fderiv ℝ f) := hs.fderiv (𝕜 := ℝ)
  have hs'' : HasCompactSupport (fderiv ℝ (fderiv ℝ f)) := hs'.fderiv (𝕜 := ℝ)
  -- Bound the three compact continuous functions and take their common maximum.
  obtain ⟨a, ha⟩ := hs.exists_bound_of_continuous hf.continuous
  obtain ⟨b, hb⟩ := hs'.exists_bound_of_continuous (hf.continuous_fderiv (by norm_num))
  obtain ⟨c, hc⟩ := hs''.exists_bound_of_continuous (hf'.continuous_fderiv (by norm_num))
  refine ⟨max 0 (max a (max b c)), le_max_left _ _, fun z => ?_⟩
  exact ⟨(ha z).trans (le_max_of_le_right (le_max_left _ _)),
    (hb z).trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))),
    (hc z).trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))⟩
/-- The terminal Whittaker numerator in `exists_finite_start_toda_row_lift_transition`
can be absorbed in a compact test. The product and its first two derivatives
are bounded, as required for O'Connell, Section 8. -/
theorem toda_whittaker_terminal_test_bounds (n : ℕ) (ψ : TodaState n → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (F : TodaState (n + 1) × TodaState n → ℝ)
    (hF : ContDiff ℝ 2 F) (hFc : HasCompactSupport F) :
    let G := fun z : TodaState (n + 1) × TodaState n => ψ z.2 * F z
    ContDiff ℝ 2 G ∧ HasCompactSupport G ∧ ∃ b : ℝ, 0 ≤ b ∧ ∀ z,
      ‖G z‖ ≤ b ∧ ‖fderiv ℝ G z‖ ≤ b ∧ ‖fderiv ℝ (fderiv ℝ G) z‖ ≤ b := by
  intro G
  -- Absorb the numerator before estimating any derivative of the test.
  have hG : ContDiff ℝ 2 G := ((hψ.of_le (by simp)).comp contDiff_snd).mul hF
  have hGc : HasCompactSupport G := hFc.mul_left
  -- The product has compactly supported continuous first and second derivatives.
  exact ⟨hG, hGc, compact_test_two_derivative_bounds G hG hGc⟩
/-- The positive initial Whittaker normalization in
`exists_finite_start_toda_row_lift_transition` is smooth and has bounded first
and second derivatives on every closed unit ball; O'Connell, Section 8. -/
theorem toda_whittaker_reciprocal_local_bounds (n : ℕ) (ψ : TodaState n → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hv : ∀ y, whittaker_value n y (ψ y)) :
    let q := fun z : TodaState (n + 1) × TodaState n => (ψ z.2)⁻¹
    ContDiff ℝ 2 q ∧ ∀ x, ∃ b : ℝ, 0 ≤ b ∧ ∀ z ∈ Metric.closedBall x 1,
      ‖q z‖ ≤ b ∧ ‖fderiv ℝ q z‖ ≤ b ∧ ‖fderiv ℝ (fderiv ℝ q) z‖ ≤ b := by
  intro q
  -- Positivity of the guarded Whittaker value makes the literal reciprocal smooth.
  have hq : ContDiff ℝ 2 q :=
    ((hψ.of_le (by simp)).comp contDiff_snd).inv (fun z => ne_of_gt (hv z.2).2.1)
  have hq' : ContDiff ℝ 1 (fderiv ℝ q) := hq.fderiv_right (by norm_num)
  refine ⟨hq, fun x => ?_⟩
  -- Finite dimensionality makes the closed unit ball compact, including its boundary.
  have hc : Continuous (fun z => max ‖q z‖
      (max ‖fderiv ℝ q z‖ ‖fderiv ℝ (fderiv ℝ q) z‖)) :=
    hq.continuous.norm.max ((hq.continuous_fderiv (by norm_num)).norm.max
      (hq'.continuous_fderiv (by norm_num)).norm)
  obtain ⟨b, hb⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 0 b, le_max_left _ _, fun z hz => ?_⟩
  have hmax : max ‖q z‖ (max ‖fderiv ℝ q z‖ ‖fderiv ℝ (fderiv ℝ q) z‖) ≤ b := by
    have h := hb z hz
    rwa [Real.norm_eq_abs, abs_of_nonneg (le_max_of_le_left (norm_nonneg _))] at h
  -- One local constant controls the value, gradient, and Hessian simultaneously.
  have h := hmax.trans (le_max_right 0 b)
  exact ⟨(le_max_left _ _).trans h, (le_max_of_le_right (le_max_left _ _)).trans h,
    (le_max_of_le_right (le_max_right _ _)).trans h⟩
/-- The literal killing factor in O'Connell, Section 8 has first differential
bounded by two, by `toda_killing_affine_derivative_bounds`. -/
theorem toda_killing_derivative_bound (n : ℕ) (t : ℝ≥0) (v : InputPaths n)
    (y : TodaState n) :
    IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal))) MeasureTheory.volume 0 (t : ℝ) ∧
    ‖fderiv ℝ (fun z : TodaState n => Real.exp (-(∫ r : ℝ in 0..(t : ℝ),
      ∑ i : Fin n, Real.exp ((z i.succ + v i.succ r.toNNReal) -
        (z i.castSucc + v i.castSucc r.toNNReal))))) y‖ ≤ 2 := by
  let f := fun z : TodaState n => Real.exp (-(∫ r : ℝ in 0..(t : ℝ),
    ∑ i : Fin n, Real.exp ((z i.succ + v i.succ r.toNNReal) -
      (z i.castSucc + v i.castSucc r.toNNReal))))
  -- Retain the time integrability certificate of the actual killing potential.
  refine ⟨(row_lift_killing_factor_le_one n t y v).1, ?_⟩
  -- Smoothness identifies every line derivative with evaluation of the differential.
  have hf : ContDiff ℝ 2 f := (contDiff_toda_killing_factor n t v 2).2
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro h
  have he : deriv (fun a : ℝ => f (y + a • h)) 0 = fderiv ℝ f y h := by
    simpa only [zero_smul, add_zero] using
      (hf.differentiable (by norm_num) (y + (0 : ℝ) • h)).deriv_comp_add_smul
  -- The affine bound is independent of the initial state and the driver.
  rw [Real.norm_eq_abs, ← he]
  exact (toda_killing_affine_derivative_bounds n t y h v).2.1
/-- The joint endpoint of O'Connell, Section 8 is smooth jointly in its start
and both compact drivers, by `contDiff_chosen_toda_row_lift`. -/
theorem contDiff_chosen_toda_joint_endpoint_with_drivers (n : ℕ) (t : ℝ≥0)
    (k : WithTop ℕ∞) :
    ContDiff ℝ k (fun z : (TodaState (n + 1) × TodaState n) ×
      (C(Iic t, EuclideanSpace ℝ (Fin (n + 1))) × C(Iic t, ℝ)) =>
        (Classical.choose (exists_toda_row_lift_path n) t z.1.1
          (z.2.1 + ContinuousMap.const (Iic t) (WithLp.toLp 2 z.1.2)) z.2.2 ⟨t, le_rfl⟩,
          fun i => z.1.2 i + z.2.1 ⟨t, le_rfl⟩ i)) := by
  -- Translation by the lower start is smooth jointly with the unshifted driver.
  have hp : ContDiff ℝ k (fun z : (TodaState (n + 1) × TodaState n) ×
      (C(Iic t, EuclideanSpace ℝ (Fin (n + 1))) × C(Iic t, ℝ)) =>
        z.2.1 + ContinuousMap.const (Iic t) (WithLp.toLp 2 z.1.2)) :=
    contDiff_snd.fst.add ((ContinuousLinearMap.const ℝ (Iic t)).contDiff.comp
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) => ℝ)).symm.contDiff.comp
        contDiff_fst.snd))
  -- Evaluate the jointly smooth chosen upper path at the terminal time.
  have hu := (ContinuousMap.evalCLM ℝ (⟨t, le_rfl⟩ : Iic t) :
    C(Iic t, TodaState (n + 1)) →L[ℝ] TodaState (n + 1)).contDiff.comp
      ((contDiff_chosen_toda_row_lift n t k).comp
        (contDiff_fst.fst.prodMk (hp.prodMk contDiff_snd.snd)))
  -- Lower terminal evaluation and addition are continuous linear operations.
  exact hu.prodMk (contDiff_pi.mpr fun i =>
    ((contDiff_apply ℝ ℝ i).comp contDiff_fst.snd).add
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) => ℝ) i).contDiff.comp
        ((ContinuousMap.evalCLM ℝ (⟨t, le_rfl⟩ : Iic t) :
          C(Iic t, EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ]
            EuclideanSpace ℝ (Fin (n + 1))).contDiff.comp contDiff_snd.fst)))

end PathLaws.Polymer.OCY
