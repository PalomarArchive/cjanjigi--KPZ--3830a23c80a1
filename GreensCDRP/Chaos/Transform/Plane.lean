module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.Pi


import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic

/-!
# Planar changes of variables for the CDRP symmetries of `lem:cov`.
The product-measure facts also apply to the transported chaos kernels.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

/-- The power of a constant multiple of planar Lebesgue measure. (transport geometry for `lem:cov`). -/
theorem pi_smul_volume_plane (c : ℝ≥0∞) [SigmaFinite (c • (volume : Measure (ℝ × ℝ)))]
    (k : ℕ) :
    Measure.pi (fun _ : Fin k => c • (volume : Measure (ℝ × ℝ))) =
      c ^ k • Measure.pi (fun _ : Fin k => (volume : Measure (ℝ × ℝ))) := by
  refine Measure.pi_eq fun s _ => ?_
  rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul]
  simp only [Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- A plane map scaling volume by a constant acts quasi-measure-preservingly on `k`-tuples. (transport geometry for `lem:cov`). -/
theorem quasiMeasurePreserving_plane_pi (F : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ)) (c : ℝ≥0∞)
    (hF : (volume : Measure (ℝ × ℝ)).map F = c • volume) (k : ℕ) :
    Measure.QuasiMeasurePreserving (fun (q : Fin k → ℝ × ℝ) (i : Fin k) => F (q i))
      (Measure.pi fun _ : Fin k => (volume : Measure (ℝ × ℝ)))
      (Measure.pi fun _ : Fin k => (volume : Measure (ℝ × ℝ))) := by
  have := F.sigmaFinite_map (μ := (volume : Measure (ℝ × ℝ)))
  have : SigmaFinite (c • (volume : Measure (ℝ × ℝ))) := hF ▸ this
  refine ⟨measurable_pi_iff.2 fun i => F.measurable.comp (measurable_pi_apply i), ?_⟩
  rw [Measure.pi_map_pi (fun _ => F.measurable.aemeasurable), hF, pi_smul_volume_plane]
  exact Measure.smul_absolutelyContinuous

/-- The planar change of variables for the indicated CDRP symmetry (`lem:cov`). -/
theorem plane_shift_map_volume (u z : ℝ) :
    ∃ F : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ),
      (∀ q, F q = (q.1 + u, q.2 + z)) ∧
      (volume : Measure (ℝ × ℝ)).map F = volume := by
  refine ⟨MeasurableEquiv.addRight (u, z), fun _ => rfl, ?_⟩
  exact ((measurePreserving_add_right (volume : Measure ℝ) u).prod
    (measurePreserving_add_right volume z)).map_eq

/-- The planar change of variables for the indicated CDRP symmetry (`lem:cov`). -/
theorem plane_timeReflection_map_volume :
    ∃ F : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ),
      (∀ q, F q = (-q.1, q.2)) ∧
      (volume : Measure (ℝ × ℝ)).map F = volume := by
  refine ⟨(MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ),
    fun _ => rfl, ?_⟩
  exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).prod
    (MeasurePreserving.id volume)).map_eq

/-- The planar change of variables for the indicated CDRP symmetry (`lem:cov`). -/
theorem plane_spaceReflection_map_volume :
    ∃ F : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ),
      (∀ q, F q = (q.1, -q.2)) ∧
      (volume : Measure (ℝ × ℝ)).map F = volume := by
  refine ⟨(MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ),
    fun _ => rfl, ?_⟩
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (Measure.measurePreserving_neg volume)).map_eq

/-- The planar change of variables for the indicated CDRP symmetry (`lem:cov`). -/
theorem plane_shear_map_volume (r ν : ℝ) :
    ∃ F : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ),
      (∀ q, F q = (q.1, q.2 + ν * (q.1 - r))) ∧
      (volume : Measure (ℝ × ℝ)).map F = volume := by
  let F : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    { toFun := fun q => (q.1, q.2 + ν * (q.1 - r))
      invFun := fun q => (q.1, q.2 - ν * (q.1 - r))
      left_inv := fun _ => Prod.ext rfl (add_sub_cancel_right _ _)
      right_inv := fun _ => Prod.ext rfl (sub_add_cancel _ _)
      measurable_toFun := by
        change Measurable (fun q : ℝ × ℝ => (q.1, q.2 + ν * (q.1 - r)))
        fun_prop
      measurable_invFun := by
        change Measurable (fun q : ℝ × ℝ => (q.1, q.2 - ν * (q.1 - r)))
        fun_prop }
  refine ⟨F, fun _ => rfl, ?_⟩
  exact ((MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g := fun a b => b + ν * (a - r)) (by fun_prop)
    (ae_of_all _ fun a => (measurePreserving_add_right volume (ν * (a - r))).map_eq)).map_eq

/-- The planar change of variables for the indicated CDRP symmetry (`lem:cov`). -/
theorem plane_dilation_map_volume (l : ℝ) (hl : 0 < l) :
    ∃ F : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ),
      (∀ q, F q = (l ^ 2 * q.1, l * q.2)) ∧
      (volume : Measure (ℝ × ℝ)).map F =
        ENNReal.ofReal ((l ^ 3)⁻¹) • volume := by
  refine ⟨(MeasurableEquiv.mulLeft₀ (l ^ 2) (pow_ne_zero 2 hl.ne')).prodCongr
    (MeasurableEquiv.mulLeft₀ l hl.ne'), fun _ => rfl, ?_⟩
  change Measure.map (Prod.map (fun a => l ^ 2 * a) (fun b => l * b))
      ((volume : Measure ℝ).prod volume) = _
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Real.map_volume_mul_left (pow_ne_zero 2 hl.ne'),
    Real.map_volume_mul_left hl.ne', Measure.prod_smul_left, Measure.prod_smul_right,
    smul_smul, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  rw [abs_of_pos (inv_pos.mpr (pow_pos hl 2)), abs_of_pos (inv_pos.mpr hl),
    ← mul_inv, ← pow_succ]

/-- The planar change of variables for the indicated CDRP symmetry (`lem:cov`). -/
theorem plane_coordinatePermutation_measurePreserving
    (k : ℕ) (σ : Equiv.Perm (Fin k)) :
    MeasurePreserving (fun q : Fin k → ℝ × ℝ => q ∘ σ)
      (volume : Measure (Fin k → ℝ × ℝ)) volume := by
  convert volume_measurePreserving_piCongrLeft (fun _ : Fin k => ℝ × ℝ) σ.symm using 1
  funext q i
  have h := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : Fin k => ℝ × ℝ) σ.symm q (σ i)
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using h.symm

end GreensCDRP

end


