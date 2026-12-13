module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Affine transport of Haar densities

Change of variables by invertible affine maps, and product-plane volume formulas
for the symmetries in `sec:WNsetting` and `prop:mixing`.
-/

@[expose] public section

namespace HermiteSobolev

open MeasureTheory MeasureTheory.Measure Filter
open scoped Topology ENNReal

/-- Affine change of variables for Haar densities (`sec:WNsetting`). -/
theorem _root_.MeasureTheory.Measure.map_affine_withDensity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ρ : Measure E) [IsAddHaarMeasure ρ]
    (A : E ≃L[ℝ] E) (b : E)
    (p : E → ℝ≥0∞) (hp : Measurable p) :
    (ρ.withDensity p).map (fun x => A x + b) =
      ρ.withDensity (fun y =>
        ENNReal.ofReal |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹| *
          p (A.symm (y - b))) := by
  let c := ENNReal.ofReal |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹|
  have hF : Measurable (fun x => A x + b) := by fun_prop
  have hq : Measurable (fun y => p (A.symm (y - b))) := hp.comp (by fun_prop)
  -- The linear determinant factor survives translation unchanged.
  have hmap : ρ.map (fun x => A x + b) = c • ρ := by
    rw [show (fun x => A x + b) = (fun x => x + b) ∘ A from rfl,
      ← Measure.map_map (by fun_prop) A.continuous.measurable]
    rw [show ρ.map A = c • ρ from
      Measure.map_linearMap_addHaar_eq_smul_addHaar ρ A.toLinearEquiv.isUnit_det'.ne_zero,
      Measure.map_smul _ (by fun_prop), (measurePreserving_add_right ρ b).map_eq]
  -- Transport the density by the inverse affine map on each measurable set.
  have hdensity : (ρ.withDensity p).map (fun x => A x + b) =
      (ρ.map (fun x => A x + b)).withDensity (fun y => p (A.symm (y - b))) := by
    ext s hs
    rw [Measure.map_apply hF hs, withDensity_apply _ (hF hs),
      withDensity_apply _ hs, setLIntegral_map hs hq hF]
    simp only [add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
  rw [hdensity, hmap, withDensity_smul_measure]
  exact (withDensity_smul c hq).symm

/-- Translation preserves planar volume (`sec:WNsetting`). -/
theorem measurePreserving_plane_shift (s y : ℝ) :
    MeasurePreserving (fun z : ℝ × ℝ => (z.1 + s, z.2 + y)) volume volume := by
  exact (measurePreserving_add_right (volume : Measure ℝ) s).prod
    (measurePreserving_add_right volume y)

/-- A fiberwise translation preserves planar volume (`prop:mixing`). -/
theorem measurePreserving_plane_shear (s a : ℝ) :
    MeasurePreserving
      (fun z : ℝ × ℝ => (z.1, z.2 + a * (z.1 - s))) volume volume := by
  -- Each vertical fiber is translated, while the first coordinate is fixed.
  exact (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g := fun x y => y + a * (x - s)) (by fun_prop)
    (ae_of_all _ fun x => (measurePreserving_add_right volume (a * (x - s))).map_eq)

/-- Reflection of time preserves planar volume (`sec:WNsetting`). -/
theorem measurePreserving_time_reflection :
    MeasurePreserving (fun z : ℝ × ℝ => (-z.1, z.2)) volume volume := by
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
    (MeasurePreserving.id volume)

/-- Reflection of space preserves planar volume (`sec:WNsetting`). -/
theorem measurePreserving_space_reflection :
    MeasurePreserving (fun z : ℝ × ℝ => (z.1, -z.2)) volume volume := by
  exact (MeasurePreserving.id (volume : Measure ℝ)).prod
    (Measure.measurePreserving_neg volume)

/-- Positive coordinate dilations rescale planar volume (`sec:WNsetting`). -/
theorem map_plane_dilation (α lam : ℝ) (hα : 0 < α) (hlam : 0 < lam) :
    (volume : Measure (ℝ × ℝ)).map
        (fun z => (α * z.1, lam * z.2)) =
      ENNReal.ofReal (α * lam)⁻¹ • volume := by
  -- Apply the one-dimensional scaling formula to the two product factors.
  change Measure.map (Prod.map (fun x => α * x) (fun y => lam * y))
    ((volume : Measure ℝ).prod volume) = _
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Real.map_volume_mul_left hα.ne', Real.map_volume_mul_left hlam.ne',
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  rw [abs_of_pos (inv_pos.mpr hα), abs_of_pos (inv_pos.mpr hlam), ← mul_inv]
  rfl

end HermiteSobolev
