module

public import GreensCDRP.Frozen.KMG.IsCoordinatewiseOrdered
public import GreensCDRP.Frozen.Assumptions.WeylChamber
public import PathLaws.Measure.DeterminantSubspacePreimage
public import PathLaws.Measure.AEDeterminant
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The localization, subspace, and Fubini steps of `prop:KMG`. -/

@[expose] public section

open MeasureTheory Set

namespace GreensCDRP

private theorem ordered_boxes_of_subset_chamber {n : ℕ}
    (B : Fin n → Set ℝ) (q : Fin n → ℝ) (hq : q ∈ Set.pi univ B)
    (hB : Set.pi univ B ⊆ weylChamber n) : IsCoordinatewiseOrdered B := by
  intro i j hij a ha b hb
  let p := Function.update (Function.update q i a) j b
  have hp : p ∈ Set.pi univ B := by
    exact (update_mem_pi_iff_of_mem
      ((update_mem_pi_iff_of_mem hq).mpr (fun _ => ha))).mpr (fun _ => hb)
  have hpij := hB hp hij
  simpa only [p, Function.update_of_ne (ne_of_lt hij), Function.update_self] using hpij

private theorem nonneg_of_ordered_box_integrals {n : ℕ}
    (d : (Fin n → ℝ) → ℝ) (hd : Continuous d)
    (hint : ∀ B : Fin n → Set ℝ,
      MeasurableSet (Set.pi univ B) → IsCoordinatewiseOrdered B →
      IntegrableOn d (Set.pi univ B) ∧ 0 ≤ ∫ w in Set.pi univ B, d w) :
    ∀ q ∈ weylChamber n, 0 ≤ d q := by
  intro q hq
  by_contra hneg
  have hlt : d q < 0 := lt_of_not_ge hneg
  -- A negative value gives an ordered open product on which the determinant is negative.
  have hch : IsOpen (weylChamber n) := by
    have heq : weylChamber n =
        ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), {w : Fin n → ℝ | w i < w j} := by
      ext w
      simp only [weylChamber, mem_ofPred_eq, mem_iInter, StrictMono]
    rw [heq]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply i) (continuous_apply j)
  obtain ⟨B, hB, hsub⟩ := isOpen_pi_iff'.mp
    (hch.inter (isOpen_lt hd continuous_const)) q ⟨hq, hlt⟩
  have hqB : q ∈ Set.pi univ B := fun i _ => (hB i).2
  have hBm : MeasurableSet (Set.pi univ B) :=
    MeasurableSet.univ_pi (fun i => (hB i).1.measurableSet)
  obtain ⟨hdi, hnonneg⟩ := hint B hBm
    (ordered_boxes_of_subset_chamber B q hqB (fun w hw => (hsub hw).1))
  -- A strictly negative integrable function has negative integral on this positive-volume box.
  have hvol : 0 < (volume : Measure (Fin n → ℝ)) (Set.pi univ B) :=
    (isOpen_set_pi finite_univ (fun i _ => (hB i).1)).measure_pos volume ⟨q, hqB⟩
  have hsign : ∀ᵐ w ∂volume.restrict (Set.pi univ B), 0 ≤ -d w :=
    (ae_restrict_mem hBm).mono (fun w hw => (neg_pos.mpr (hsub hw).2).le)
  have hsupp : Set.pi univ B ⊆ Function.support (fun w => -d w) :=
    fun w hw => ne_of_gt (neg_pos.mpr (hsub hw).2)
  have hsuppvol : 0 < (volume.restrict (Set.pi univ B)) (Function.support (fun w => -d w)) := by
    change 0 < (volume.restrict (Set.pi univ B)) (Function.support (-d))
    have hsupp' : Set.pi univ B ⊆ Function.support (-d) := hsupp
    rw [Measure.restrict_apply hd.neg.isOpen_support.measurableSet,
      inter_eq_right.mpr hsupp']
    exact hvol
  have hpositive := (integral_pos_iff_support_of_nonneg_ae hsign hdi.neg).mpr hsuppvol
  rw [integral_neg] at hpositive
  exact (not_lt_of_ge hnonneg) (neg_pos.mp hpositive)

/-- In `prop:KMG` and amended D1, ordered integral identities give nonnegativity,
and positive integrals on separated Borel products give almost-everywhere
nonsingularity through the accepted subspace and Fubini lemmas. Positive
determinant factors transfer both conclusions to the Green determinant. -/
theorem kmg_half_determinant_of_integrals {n : ℕ} (hn : 0 < n)
    (v : ℝ → Fin n → ℝ) (hv : Continuous v)
    (f c : (Fin n → ℝ) → ℝ) (hc : ∀ w, 0 < c w)
    (hfactor : ∀ w, Matrix.det (fun i j => v (w j) i) = c w * f w)
    (hint : ∀ B : Fin n → Set ℝ,
      MeasurableSet (Set.pi univ B) → IsCoordinatewiseOrdered B →
      IntegrableOn (fun w => Matrix.det (fun i j => v (w j) i)) (Set.pi univ B) ∧
        0 ≤ ∫ w in Set.pi univ B, Matrix.det (fun i j => v (w j) i))
    (hpos : ∀ (B : Fin n → Set ℝ) (K δ : ℝ), 0 < K → 0 < δ →
      (∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, x + δ < y) →
      (∀ i, MeasurableSet (B i) ∧ B i ⊆ Icc (-K) K ∧ 0 < volume (B i)) →
      0 < ∫ w in Set.pi univ B, Matrix.det (fun i j => v (w j) i)) :
    (∀ w ∈ weylChamber n, 0 ≤ f w) ∧
      ∀ᵐ w ∂(volume : Measure (Fin n → ℝ)), f w ≠ 0 := by
  -- Localize the continuous determinant to ordered open boxes.
  have hd : Continuous (fun w : Fin n → ℝ => Matrix.det (fun i j => v (w j) i)) :=
    (continuous_pi fun i => continuous_pi fun j =>
      ((continuous_apply i).comp hv).comp (continuous_apply j)).matrix_det
  have hnonneg := nonneg_of_ordered_box_integrals _ hd hint
  -- Positive Borel product tests exclude every proper subspace preimage.
  have hnull := PathLaws.measure_preimage_submodule_eq_zero_of_pos_det_integral
    hn v hv.measurable (by
      intro B K δ hK hδ hsep hB
      have hord : IsCoordinatewiseOrdered B := by
        intro i j hij x hx y hy
        exact (lt_add_of_pos_right x hδ).trans (hsep i j hij x hx y hy)
      exact ⟨(hint B (MeasurableSet.univ_pi (fun i => (hB i).1)) hord).1,
        hpos B K δ hK hδ hsep hB⟩)
  -- Fubini gives full-product nonsingularity; remove the positive factors.
  have hae := PathLaws.ae_det_ne_zero_of_null_subspace_preimages
    volume v hv.measurable hnull
  constructor
  · intro w hw
    exact nonneg_of_mul_nonneg_right (hfactor w ▸ hnonneg w hw) (hc w)
  · change ∀ᵐ w ∂Measure.pi (fun _ : Fin n => (volume : Measure ℝ)), f w ≠ 0
    filter_upwards [hae] with w hw
    intro hzero
    apply hw
    rw [hfactor w, hzero, mul_zero]

end GreensCDRP

end
