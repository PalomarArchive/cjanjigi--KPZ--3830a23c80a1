module

public import HermiteSobolev.Frozen.Symmetry.PlaneAction
public import HermiteSobolev.Frozen.Symmetry.InverseSymmetry
public import HermiteSobolev.Measure.AffineTransport

/-!
# Congruence and inverses of the plane actions

The six actions in `S7` respect equality almost everywhere and are undone by
the inverse parameters listed in `sec:WNsetting`.
-/

@[expose] public section

noncomputable section

namespace HermiteSobolev

open MeasureTheory

/-- Each action in `S7` preserves equality almost everywhere. -/
theorem planeAction_congr_ae (q : Symmetry) {f g : Plane → ℝ}
    (hfg : f =ᵐ[volume] g) : planeAction q f =ᵐ[volume] planeAction q g := by
  -- The coordinate maps preserve null sets; the amplitudes preserve equality.
  cases q with
  | shift s y =>
    exact (measurePreserving_plane_shift s y).quasiMeasurePreserving.ae_eq_comp hfg
  | shear s a =>
    exact (measurePreserving_plane_shear s a).quasiMeasurePreserving.ae_eq_comp hfg
  | timeReflection =>
    exact measurePreserving_time_reflection.quasiMeasurePreserving.ae_eq_comp hfg
  | spaceReflection =>
    exact measurePreserving_space_reflection.quasiMeasurePreserving.ae_eq_comp hfg
  | dilation α lam hα hlam =>
    have hns : Measure.QuasiMeasurePreserving
        (fun z : Plane => (α * z.1, lam * z.2)) volume volume :=
      ⟨by fun_prop, map_plane_dilation α lam hα hlam ▸ Measure.smul_absolutelyContinuous⟩
    filter_upwards [hns.ae_eq_comp hfg] with z hz
    exact congrArg (Real.sqrt (α * lam) * ·) hz
  | negation =>
    filter_upwards [hfg] with z hz
    exact congrArg Neg.neg hz

/-- Taking inverse parameters twice returns the generator (`sec:WNsetting`). -/
theorem inverseSymmetry_involutive : Function.Involutive inverseSymmetry := by
  intro q
  -- Negating twice or taking the reciprocal twice restores each parameter.
  cases q <;> simp only [inverseSymmetry, neg_neg, inv_inv]

/-- An action undoes its inverse pointwise (`S7`, `sec:WNsetting`). -/
theorem planeAction_inverse (q : Symmetry) (f : Plane → ℝ) (z : Plane) :
    planeAction q (planeAction (inverseSymmetry q) f) z = f z := by
  -- Cancel the coordinate substitutions and, for dilation, the square-root factors.
  cases q with
  | shift s y => simp only [planeAction, inverseSymmetry, add_neg_cancel_right]
  | shear s a =>
    change f (z.1, z.2 + a * (z.1 - s) + -a * (z.1 - s)) = f z
    congr 1
    apply Prod.ext
    · rfl
    · dsimp
      ring
  | timeReflection => simp only [planeAction, inverseSymmetry, neg_neg]
  | spaceReflection => simp only [planeAction, inverseSymmetry, neg_neg]
  | dilation α lam hα hlam =>
    change Real.sqrt (α * lam) * (Real.sqrt (α⁻¹ * lam⁻¹) *
      f (α⁻¹ * (α * z.1), lam⁻¹ * (lam * z.2))) = f z
    rw [inv_mul_cancel_left₀ hα.ne', inv_mul_cancel_left₀ hlam.ne',
      ← mul_assoc, ← mul_inv, Real.sqrt_inv,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (mul_pos hα hlam)).ne', one_mul]
  | negation => simp only [planeAction, inverseSymmetry, neg_neg]

/-- The inverse action also undoes the action pointwise (`S7`, `sec:WNsetting`). -/
theorem planeAction_inverse_left (q : Symmetry) (f : Plane → ℝ) (z : Plane) :
    planeAction (inverseSymmetry q) (planeAction q f) z = f z := by
  -- Apply the first orientation to the inverse generator.
  have h := planeAction_inverse (inverseSymmetry q) f z
  rwa [inverseSymmetry_involutive q] at h

end HermiteSobolev

end

end
