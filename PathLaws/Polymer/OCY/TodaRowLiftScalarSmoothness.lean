module

public import PathLaws.Polymer.OCY.TodaRowLiftScalar
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

/-! # Smooth scalar path operators -/

open MeasureTheory Set
open scoped NNReal Topology

namespace PathLaws.Polymer.OCY.RowLiftAux

/-- The running primitive of `rowPrimitive` is a continuous linear operator. -/
noncomputable def rowPrimitiveCLM (t : ℝ≥0) : C(Iic t, ℝ) →L[ℝ] C(Iic t, ℝ) where
  toFun := rowPrimitive t
  map_add' f g := by
    -- Linearity holds pointwise by interval-integral additivity.
    ext u
    change (∫ r in (0 : ℝ)..(u.1 : ℝ), (f + g) (rowClamp t r)) = _
    exact intervalIntegral.integral_add
      ((f.continuous.comp (rowClamp t).continuous).intervalIntegrable _ _)
      ((g.continuous.comp (rowClamp t).continuous).intervalIntegrable _ _)
  map_smul' c f := by
    -- Scalar multiplication commutes with the same interval integral.
    ext u
    change (∫ r in (0 : ℝ)..(u.1 : ℝ), c • f (rowClamp t r)) = _
    exact intervalIntegral.integral_smul c _
  cont := continuous_rowPrimitive t

/-- The operator `rowPrimitive` is smooth of every order. -/
theorem contDiff_rowPrimitive (t : ℝ≥0) (n : WithTop ℕ∞) :
    ContDiff ℝ n (rowPrimitive t) :=
  (rowPrimitiveCLM t).contDiff

/-- The pointwise exponential on compact scalar paths is smooth, as in `rowFactor`. -/
theorem contDiff_path_exp (t : ℝ≥0) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun f : C(Iic t, ℝ) =>
      (⟨fun u => Real.exp (f u), f.continuous.rexp⟩ : C(Iic t, ℝ))) := by
  -- The Banach-algebra exponential is analytic and evaluates pointwise.
  have he : (fun f : C(Iic t, ℝ) =>
      (⟨fun u => Real.exp (f u), f.continuous.rexp⟩ : C(Iic t, ℝ))) =
      NormedSpace.exp := by
    funext f
    ext u
    change Real.exp (f u) = NormedSpace.exp f u
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℝ u)
      (continuous_eval_const u) f).symm
  rw [he]
  exact contDiff_iff_contDiffAt.mpr fun f => (NormedSpace.exp_analytic (𝕂 := ℝ) f).contDiffAt

/-- The factor `rowFactor` is jointly smooth in its two scalar paths. -/
theorem contDiff_rowFactor (t : ℝ≥0) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun ap : C(Iic t, ℝ) × C(Iic t, ℝ) =>
      rowFactor t ap.1 ap.2) := by
  -- Subtract the inputs, exponentiate pointwise, and integrate the result.
  have he := (contDiff_path_exp t n).comp (contDiff_fst.sub contDiff_snd)
  exact contDiff_const.add ((contDiff_rowPrimitive t n).comp he)


private theorem exp_path_apply (t : ℝ≥0) (f : C(Iic t, ℝ)) (u : Iic t) :
    NormedSpace.exp f u = Real.exp (f u) := by
  -- Evaluation is a continuous algebra homomorphism and commutes with exponential.
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℝ u) (continuous_eval_const u) f

private theorem local_log_path (t : ℝ≥0) (n : WithTop ℕ∞) (f : C(Iic t, ℝ))
    (hf : ∀ u, 0 < f u) :
    ∃ L : C(Iic t, ℝ) → C(Iic t, ℝ), ContDiffAt ℝ n L f ∧
      ∀ᶠ g in nhds f, ∀ u, Real.log (g u) = L g u := by
  classical
  -- A positive path is the exponential of its pointwise logarithm.
  let x : C(Iic t, ℝ) := ⟨fun u => Real.log (f u), f.continuous.log (fun u => (hf u).ne')⟩
  have hx : NormedSpace.exp x = f := by
    ext u
    rw [exp_path_apply]
    exact Real.exp_log (hf u)
  -- Multiplication by the exponential has inverse multiplication by its opposite.
  let e : C(Iic t, ℝ) ≃L[ℝ] C(Iic t, ℝ) :=
    { toFun := fun y => NormedSpace.exp x * y
      invFun := fun y => NormedSpace.exp (-x) * y
      map_add' := fun y z => mul_add _ _ _
      map_smul' := fun c y => by ext u; simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
      left_inv := fun y => by
        dsimp only
        rw [← mul_assoc, ← NormedSpace.exp_add_of_commute (Commute.all _ _), neg_add_cancel,
          NormedSpace.exp_zero, one_mul]
      right_inv := fun y => by
        dsimp only
        rw [← mul_assoc, ← NormedSpace.exp_add_of_commute (Commute.all _ _), add_neg_cancel,
          NormedSpace.exp_zero, one_mul]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hd : HasFDerivAt (NormedSpace.exp : C(Iic t, ℝ) → C(Iic t, ℝ))
      (e : C(Iic t, ℝ) →L[ℝ] C(Iic t, ℝ)) x := by
    convert (hasFDerivAt_exp (𝕂 := ℝ) (x := x)) using 1
    ext y u
    rfl
  let hs : ContDiffAt ℝ (⊤ : WithTop ℕ∞)
      (NormedSpace.exp : C(Iic t, ℝ) → C(Iic t, ℝ)) x :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  have hi := hs.to_localInverse hd (by simp)
  have hr := (hs.hasStrictFDerivAt' hd (by simp)).eventually_right_inverse
  -- The inverse chart expresses nearby paths as exponentials pointwise.
  refine ⟨hs.localInverse hd (by simp), ?_, ?_⟩
  · rw [← hx]
    exact hi.of_le le_top
  · rw [← hx]
    filter_upwards [hr] with g hg u
    have hgu := congrArg (fun h : C(Iic t, ℝ) => h u) hg
    rw [← hgu, exp_path_apply, Real.log_exp]
    rfl


/-- The scalar path map `rowScalar` is jointly smooth in its two input paths. -/
theorem contDiff_rowScalar (t : ℝ≥0) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun ap : C(Iic t, ℝ) × C(Iic t, ℝ) =>
      rowScalar t ap.1 ap.2) := by
  classical
  apply contDiff_iff_contDiffAt.mpr
  intro ap
  -- The actual factor is positive at every time, so the local logarithm applies.
  have hp : ∀ u, 0 < rowFactor t ap.1 ap.2 u := rowFactor_pos t ap.1 ap.2
  obtain ⟨L, hL, hL_eq⟩ := local_log_path t n (rowFactor t ap.1 ap.2) hp
  have hf := (contDiff_rowFactor t n).contDiffAt (x := ap)
  have hl := hL.comp ap hf
  -- Near the input pair, the chart agrees with the actual scalar calculation.
  have he : (fun bp : C(Iic t, ℝ) × C(Iic t, ℝ) =>
      rowScalar t bp.1 bp.2) =ᶠ[nhds ap]
      (fun bp : C(Iic t, ℝ) × C(Iic t, ℝ) =>
        bp.1 - L (rowFactor t bp.1 bp.2)) := by
    filter_upwards [hf.continuousAt.eventually hL_eq] with bp hbp
    ext u
    change bp.1 u - Real.log (rowFactor t bp.1 bp.2 u) = _
    rw [ContinuousMap.sub_apply, hbp u]
  exact (contDiffAt_fst.sub hl).congr_of_eventuallyEq he

end PathLaws.Polymer.OCY.RowLiftAux
