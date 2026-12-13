module

public import PathLaws.Polymer.OCY.TodaRowLiftScalarDerivativeBounds

@[expose] public section

/-! # Scalar Toda estimates along curves -/

open Set
open scoped NNReal Topology

namespace PathLaws.Polymer.OCY.RowLiftAux

/-- The first curve estimate follows from `contDiff_rowScalar` and
`abs_deriv_rowScalar_affine_le` by the chain rule. -/
theorem abs_deriv_rowScalar_curve_le (t : ℝ≥0) (a p : ℝ → C(Iic t, ℝ))
    (x : ℝ) (u : Iic t) (ha : DifferentiableAt ℝ a x)
    (hp : DifferentiableAt ℝ p x) :
    |deriv (fun y => rowScalar t (a y) (p y) u) x| ≤
      ‖deriv a x‖ + ‖deriv a x - deriv p x‖ := by
  let F : C(Iic t, ℝ) × C(Iic t, ℝ) → ℝ :=
    fun ap => rowScalar t ap.1 ap.2 u
  have hF : Differentiable ℝ F := by
    exact (ContinuousMap.evalCLM ℝ u).differentiable.comp
      ((contDiff_rowScalar t 1).differentiable (by simp))
  -- Both curves have the same tangent at the base point.
  have hc := (hF (a x, p x)).hasFDerivAt.comp_hasDerivAt x
    (ha.hasDerivAt.prodMk hp.hasDerivAt)
  have hd : HasDerivAt (fun y : ℝ => (a x + y • deriv a x, p x + y • deriv p x))
      (deriv a x, deriv p x) 0 := by
    simpa only [one_smul, zero_add, Pi.add_apply, id_eq] using
      ((hasDerivAt_const (0 : ℝ) (a x)).add ((hasDerivAt_id (0 : ℝ)).smul_const (deriv a x))).prodMk
      ((hasDerivAt_const (0 : ℝ) (p x)).add ((hasDerivAt_id (0 : ℝ)).smul_const (deriv p x)))
  have hF0 : HasFDerivAt F (fderiv ℝ F (a x, p x))
      ((fun y : ℝ => (a x + y • deriv a x, p x + y • deriv p x)) 0) := by
    simpa only [zero_smul, add_zero] using (hF (a x, p x)).hasFDerivAt
  have he := hF0.comp_hasDerivAt (0 : ℝ) hd
  -- Apply the accepted affine estimate at zero.
  have hb := abs_deriv_rowScalar_affine_le t (a x) (p x) (deriv a x) (deriv p x) u 0
  have hce : deriv (fun y => rowScalar t (a y) (p y) u) x =
      deriv (fun y : ℝ => rowScalar t (a x + y • deriv a x) (p x + y • deriv p x) u) 0 := by
    exact hc.deriv.trans he.deriv.symm
  rw [hce]
  exact hb

-- Differentiate the continuous-linear application in the chain rule.
private theorem hasDerivAt_deriv_comp_of_smooth
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (hF : ContDiff ℝ 2 F) (q v : ℝ → E) (x : ℝ) (w : E)
    (hq : ∀ y, HasDerivAt q (v y) y) (hv : HasDerivAt v w x) :
    HasDerivAt (fun y => deriv (F ∘ q) y)
      (fderiv ℝ (fderiv ℝ F) (q x) (v x) (v x) + fderiv ℝ F (q x) w) x := by
  -- Smoothness supplies the differential and its derivative.
  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hD : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  -- Differentiate the differential along the input curve and apply it to the velocity.
  have hc := (hD (q x)).hasFDerivAt.comp_hasDerivAt x (hq x)
  have ht := hc.clm_apply hv
  -- The first-order chain rule identifies this application with the composite derivative.
  have he : (fun y => deriv (F ∘ q) y) = fun y => fderiv ℝ F (q y) (v y) := by
    funext y
    exact ((hFd (q y)).hasFDerivAt.comp_hasDerivAt y (hq y)).deriv
  rw [he]
  exact ht

/-- The second curve estimate combines `contDiff_rowScalar`,
`abs_deriv_rowScalar_affine_le`, and `abs_deriv_deriv_rowScalar_affine_le`
through the second-order chain rule. -/
theorem abs_deriv_deriv_rowScalar_curve_le (t : ℝ≥0) (a p : ℝ → C(Iic t, ℝ))
    (x : ℝ) (u : Iic t) (ha : ContDiff ℝ 2 a) (hp : ContDiff ℝ 2 p) :
    |deriv (fun y => deriv (fun z => rowScalar t (a z) (p z) u) y) x| ≤
      ‖deriv (deriv a) x‖ + ‖deriv (deriv a) x - deriv (deriv p) x‖ +
        2 * ‖deriv a x - deriv p x‖ ^ 2 := by
  let F : C(Iic t, ℝ) × C(Iic t, ℝ) → ℝ :=
    fun ap => rowScalar t ap.1 ap.2 u
  let q : ℝ → C(Iic t, ℝ) × C(Iic t, ℝ) := fun y => (a y, p y)
  let v : ℝ → C(Iic t, ℝ) × C(Iic t, ℝ) := fun y => (deriv a y, deriv p y)
  let w := (deriv (deriv a) x, deriv (deriv p) x)
  have hF : ContDiff ℝ 2 F := by
    have heval : ContDiff ℝ 2 (ContinuousMap.evalCLM ℝ u : C(Iic t, ℝ) →L[ℝ] ℝ) :=
      ContinuousLinearMap.contDiff _
    exact heval.comp (contDiff_rowScalar t 2)
  have hq : ∀ y, HasDerivAt q (v y) y := fun y =>
    ((ha.differentiable (by norm_num) y).hasDerivAt).prodMk
      ((hp.differentiable (by norm_num) y).hasDerivAt)
  have hv : HasDerivAt v w x :=
    ((ha.differentiable_deriv_two x).hasDerivAt).prodMk
      ((hp.differentiable_deriv_two x).hasDerivAt)
  -- Differentiate the composite to obtain Hessian and acceleration terms.
  have hc := (hasDerivAt_deriv_comp_of_smooth F hF q v x w hq hv).deriv
  let r : ℝ → C(Iic t, ℝ) × C(Iic t, ℝ) :=
    fun y => (a x + y • deriv a x, p x + y • deriv p x)
  let d : C(Iic t, ℝ) × C(Iic t, ℝ) := (deriv a x, deriv p x)
  have hr : ∀ y, HasDerivAt r d y := by
    intro y
    simpa only [one_smul, zero_add, Pi.add_apply, id_eq] using
      ((hasDerivAt_const y (a x)).add ((hasDerivAt_id y).smul_const (deriv a x))).prodMk
      ((hasDerivAt_const y (p x)).add ((hasDerivAt_id y).smul_const (deriv p x)))
  have hd : HasDerivAt (fun _ : ℝ => d) 0 0 := hasDerivAt_const 0 d
  -- The affine curve has the same position and velocity, with zero acceleration.
  have hh := (hasDerivAt_deriv_comp_of_smooth F hF r (fun _ => d) 0 0 hr hd).deriv
  have hh' : deriv (fun y => deriv (F ∘ r) y) 0 =
      fderiv ℝ (fderiv ℝ F) (q x) (v x) (v x) := by
    simpa only [r, q, v, d, zero_smul, add_zero, map_zero, add_zero] using hh
  have hess : |fderiv ℝ (fderiv ℝ F) (q x) (v x) (v x)| ≤
      2 * ‖deriv a x - deriv p x‖ ^ 2 := by
    rw [← hh']
    exact abs_deriv_deriv_rowScalar_affine_le t (a x) (p x) (deriv a x) (deriv p x) u 0
  -- The linear acceleration term is the first affine directional derivative.
  have haccderiv : deriv (fun y : ℝ => rowScalar t
      (a x + y • deriv (deriv a) x) (p x + y • deriv (deriv p) x) u) 0 =
      fderiv ℝ F (q x) w := by
    have hlin : HasDerivAt (fun y : ℝ =>
        (a x + y • deriv (deriv a) x, p x + y • deriv (deriv p) x)) w 0 := by
      simpa only [w, one_smul, zero_add, Pi.add_apply, id_eq] using
        ((hasDerivAt_const (0 : ℝ) (a x)).add
          ((hasDerivAt_id (0 : ℝ)).smul_const (deriv (deriv a) x))).prodMk
        ((hasDerivAt_const (0 : ℝ) (p x)).add
          ((hasDerivAt_id (0 : ℝ)).smul_const (deriv (deriv p) x)))
    have hbase : HasFDerivAt F (fderiv ℝ F (q x))
        ((fun y : ℝ => (a x + y • deriv (deriv a) x,
          p x + y • deriv (deriv p) x)) 0) := by
      simpa only [q, zero_smul, add_zero] using
        (hF.differentiable (by norm_num) (q x)).hasFDerivAt
    exact (hbase.comp_hasDerivAt 0 hlin).deriv
  have hacc : |fderiv ℝ F (q x) w| ≤
      ‖deriv (deriv a) x‖ + ‖deriv (deriv a) x - deriv (deriv p) x‖ := by
    rw [← haccderiv]
    exact abs_deriv_rowScalar_affine_le t (a x) (p x)
      (deriv (deriv a) x) (deriv (deriv p) x) u 0
  -- Combine the two estimates using the triangle inequality.
  change |deriv (fun y => deriv (F ∘ q) y) x| ≤ _
  rw [hc]
  calc
    |fderiv ℝ (fderiv ℝ F) (q x) (v x) (v x) + fderiv ℝ F (q x) w| ≤
        |fderiv ℝ (fderiv ℝ F) (q x) (v x) (v x)| + |fderiv ℝ F (q x) w| := abs_add_le _ _
    _ ≤ 2 * ‖deriv a x - deriv p x‖ ^ 2 +
        (‖deriv (deriv a) x‖ + ‖deriv (deriv a) x - deriv (deriv p) x‖) := add_le_add hess hacc
    _ = _ := add_comm _ _

end PathLaws.Polymer.OCY.RowLiftAux
