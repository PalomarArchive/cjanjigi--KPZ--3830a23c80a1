module

public import HermiteSobolev.Frozen.Symmetry.L2Actions
public import HermiteSobolev.Measure.L2
public import HermiteSobolev.Symmetry.PlaneActions
public import HermiteSobolev.Frozen.Symmetry.InverseSymmetry
public import HermiteSobolev.Measure.AffineTransport
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# Normalized pullbacks on planar L²

The change of variables and inverse substitutions for the six generators in
`sec:WNsetting`, `S7`.
-/

@[expose] public section

noncomputable section

namespace HermiteSobolev

open MeasureTheory
open scoped ENNReal

private theorem pull_mem (T : Plane → Plane) (hT : Measurable T)
    (c : ℝ≥0∞) (hc : c ≠ ∞) (hm : Measure.map T volume = c • volume) (f : L2) :
    MemLp (fun z => f (T z)) 2 volume := by
  have hf : MemLp f 2 (Measure.map T volume) := by
    rw [hm]
    exact (Lp.memLp f).smul_measure hc
  exact hf.comp_of_map hT.aemeasurable

private def pull (T : Plane → Plane) (hT : Measurable T)
    (c : ℝ≥0∞) (hc : c ≠ ∞) (hm : Measure.map T volume = c • volume)
    (r : ℝ) (f : L2) : L2 :=
  ((pull_mem T hT c hc hm f).const_smul r).toLp (fun z => r * f (T z))

private theorem pull_ae (T : Plane → Plane) (hT : Measurable T)
    (c : ℝ≥0∞) (hc : c ≠ ∞) (hm : Measure.map T volume = c • volume)
    (r : ℝ) (f : L2) :
    (pull T hT c hc hm r f : Plane → ℝ) =ᵐ[volume] fun z => r * f (T z) :=
  MemLp.coeFn_toLp _

private def normalizedPull (T : Plane → Plane) (hT : Measurable T)
    (c : ℝ≥0∞) (hc : c ≠ ∞) (hm : Measure.map T volume = c • volume)
    (r : ℝ) (hr : r ^ 2 * c.toReal = 1) : L2 →ₗᵢ[ℝ] L2 where
  toFun := pull T hT c hc hm r
  map_add' f g := by
    apply Lp.ext
    have hns : Measure.QuasiMeasurePreserving T volume volume :=
      ⟨hT, hm ▸ Measure.smul_absolutelyContinuous⟩
    filter_upwards [pull_ae T hT c hc hm r (f + g),
      Lp.coeFn_add (pull T hT c hc hm r f) (pull T hT c hc hm r g),
      pull_ae T hT c hc hm r f, pull_ae T hT c hc hm r g,
      hns.ae_eq_comp (Lp.coeFn_add f g)] with z h₁ h₂ h₃ h₄ h₅
    simp only [Function.comp_apply, Pi.add_apply] at *
    rw [h₁, h₂, h₃, h₄, h₅, mul_add]
  map_smul' a f := by
    apply Lp.ext
    have hns : Measure.QuasiMeasurePreserving T volume volume :=
      ⟨hT, hm ▸ Measure.smul_absolutelyContinuous⟩
    filter_upwards [pull_ae T hT c hc hm r (a • f),
      Lp.coeFn_smul a (pull T hT c hc hm r f),
      pull_ae T hT c hc hm r f, hns.ae_eq_comp (Lp.coeFn_smul a f)] with z h₁ h₂ h₃ h₄
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at *
    rw [h₁, h₂, h₃, h₄]
    ring
  norm_map' f := by
    -- Change variables, then cancel the square of the amplitude.
    have hsq : AEStronglyMeasurable (fun z => (f z) ^ 2) (Measure.map T volume) := by
      rw [hm]
      exact ((Lp.aestronglyMeasurable f).pow 2).smul_measure c
    have hi : ∫ z, (f (T z)) ^ 2 = c.toReal * ∫ z, (f z) ^ 2 := by
      rw [← integral_map hT.aemeasurable hsq, hm, integral_smul_measure, smul_eq_mul]
    have he : ‖pull T hT c hc hm r f‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [← (L2.integrable_sq_and_integral_eq_norm_sq _).2, ← (L2.integrable_sq_and_integral_eq_norm_sq _).2]
      calc
        (∫ z, (pull T hT c hc hm r f z) ^ 2) = ∫ z, r ^ 2 * (f (T z)) ^ 2 :=
          integral_congr_ae ((pull_ae T hT c hc hm r f).mono fun z hz => by
            dsimp only at hz ⊢
            rw [hz, mul_pow])
        _ = r ^ 2 * (c.toReal * ∫ z, (f z) ^ 2) := by rw [integral_const_mul, hi]
        _ = ∫ z, (f z) ^ 2 := by rw [← mul_assoc, hr, one_mul]
    change ‖pull T hT c hc hm r f‖ = ‖f‖
    nlinarith [norm_nonneg (pull T hT c hc hm r f), norm_nonneg f]

/-- Coordinate substitutions used to construct the `S7` L² actions. -/
private def substitution : Symmetry → Plane → Plane
  | .shift s y => fun z => (z.1 + s, z.2 + y)
  | .shear s a => fun z => (z.1, z.2 + a * (z.1 - s))
  | .timeReflection => fun z => (-z.1, z.2)
  | .spaceReflection => fun z => (z.1, -z.2)
  | .dilation α lam _ _ => fun z => (α * z.1, lam * z.2)
  | .negation => fun z => z

private def amplitude : Symmetry → ℝ
  | .dilation α lam _ _ => Real.sqrt (α * lam)
  | .negation => -1
  | _ => 1

private def jacobian : Symmetry → ℝ≥0∞
  | .dilation α lam _ _ => ENNReal.ofReal (α * lam)⁻¹
  | _ => 1

private theorem substitution_measurable (q : Symmetry) : Measurable (substitution q) := by
  cases q <;> unfold substitution <;> fun_prop

private theorem jacobian_finite (q : Symmetry) : jacobian q ≠ ∞ := by
  cases q <;> simp [jacobian]

private theorem substitution_map (q : Symmetry) :
    Measure.map (substitution q) volume = jacobian q • volume := by
  cases q with
  | shift s y => simpa [substitution, jacobian] using (measurePreserving_plane_shift s y).map_eq
  | shear s a => simpa [substitution, jacobian] using (measurePreserving_plane_shear s a).map_eq
  | timeReflection => simpa [substitution, jacobian] using measurePreserving_time_reflection.map_eq
  | spaceReflection => simpa [substitution, jacobian] using measurePreserving_space_reflection.map_eq
  | dilation α lam hα hlam => exact map_plane_dilation α lam hα hlam
  | negation => simp [substitution, jacobian]

private theorem amplitude_cancel (q : Symmetry) :
    amplitude q ^ 2 * (jacobian q).toReal = 1 := by
  cases q with
  | dilation α lam hα hlam =>
    change Real.sqrt (α * lam) ^ 2 * (ENNReal.ofReal (α * lam)⁻¹).toReal = 1
    rw [Real.sq_sqrt (le_of_lt (mul_pos hα hlam)),
      ENNReal.toReal_ofReal (le_of_lt (inv_pos.mpr (mul_pos hα hlam))),
      mul_inv_cancel₀ (ne_of_gt (mul_pos hα hlam))]
  | shift s y => simp [amplitude, jacobian]
  | shear s a => simp [amplitude, jacobian]
  | timeReflection => simp [amplitude, jacobian]
  | spaceReflection => simp [amplitude, jacobian]
  | negation => simp [amplitude, jacobian]

private def actionIsometry (q : Symmetry) : L2 →ₗᵢ[ℝ] L2 :=
  normalizedPull (substitution q) (substitution_measurable q)
    (jacobian q) (jacobian_finite q) (substitution_map q)
    (amplitude q) (amplitude_cancel q)

private theorem actionIsometry_ae (q : Symmetry) (f : L2) :
    (actionIsometry q f : Plane → ℝ) =ᵐ[volume] planeAction q f := by
  have h := pull_ae (substitution q) (substitution_measurable q)
    (jacobian q) (jacobian_finite q) (substitution_map q) (amplitude q) f
  filter_upwards [h] with z hz
  change (actionIsometry q f : Plane → ℝ) z = _ at hz
  rw [hz]
  cases q <;> rcases z with ⟨t, x⟩ <;> simp [planeAction, substitution, amplitude]

private theorem actionIsometry_right_inverse (q : Symmetry) (f : L2) :
    actionIsometry q (actionIsometry (inverseSymmetry q) f) = f := by
  -- The shared plane inverse identity cancels coordinates and amplitudes together.
  apply Lp.ext
  exact (actionIsometry_ae q _).trans
    ((planeAction_congr_ae q (actionIsometry_ae (inverseSymmetry q) f)).trans
      (Filter.EventuallyEq.of_eq (funext (planeAction_inverse q f))))

/-- The family of L² isometric equivalences constructed for `S7`. -/
private def constructedL2Actions (q : Symmetry) : L2 ≃ₗᵢ[ℝ] L2 :=
  LinearIsometryEquiv.ofSurjective (actionIsometry q)
    (fun f => ⟨actionIsometry (inverseSymmetry q) f, actionIsometry_right_inverse q f⟩)

/-- The six normalized pullbacks are the unique L² actions specified in `S7`. -/
theorem L2Actions.exists_unique :
    ∃! U : Symmetry → L2 ≃ₗᵢ[ℝ] L2, IsL2Action U := by
  -- The construction is representative independent and satisfies the required formula.
  have haction : IsL2Action constructedL2Actions := by
    intro q f
    exact actionIsometry_ae q f
  refine ⟨constructedL2Actions, haction, ?_⟩
  -- Equality almost everywhere determines the L² class and hence each equivalence.
  intro U hU
  funext q
  apply LinearIsometryEquiv.ext
  intro f
  exact Lp.ext ((hU q f).trans (haction q f).symm)

/-- The inverse generator undoes any characterized L² action (S7). -/
theorem L2Actions.apply_inverse (U : L2Actions) (q : Symmetry) (f : L2) :
    U.val (inverseSymmetry q) (U.val q f) = f := by
  -- Representative congruence reduces composition to the shared pointwise law.
  apply Lp.ext
  exact (U.property (inverseSymmetry q) (U.val q f)).trans
    ((planeAction_congr_ae (inverseSymmetry q) (U.property q f)).trans
      (Filter.EventuallyEq.of_eq (funext (planeAction_inverse_left q f))))

/-- Any characterized L² action undoes its inverse generator (S7). -/
theorem L2Actions.apply_inverse_right (U : L2Actions) (q : Symmetry) (f : L2) :
    U.val q (U.val (inverseSymmetry q) f) = f := by
  simpa only [inverseSymmetry_involutive q] using
    U.apply_inverse (inverseSymmetry q) f

/-- The inverse parameter gives the inverse L² equivalence (S7). -/
theorem L2Actions.map_inverseSymmetry (U : L2Actions) (q : Symmetry) :
    U.val (inverseSymmetry q) = (U.val q).symm := by
  apply LinearIsometryEquiv.ext
  intro f
  exact (U.val q).injective ((U.apply_inverse_right q f).trans
    ((U.val q).apply_symm_apply f).symm)

/-- Existence and uniqueness of the normalized L² actions in sec:WNsetting, S7. -/
theorem exists_unique_l2_actions_provider :
    ∃! U : Symmetry → L2 ≃ₗᵢ[ℝ] L2, IsL2Action U :=
  L2Actions.exists_unique

end HermiteSobolev

end

end
