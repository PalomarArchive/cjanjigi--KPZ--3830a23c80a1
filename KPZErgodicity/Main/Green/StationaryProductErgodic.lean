module

public import KPZErgodicity.Main.Green.BrownianReanchorMixing
public import ErgodicTheory.ProductMixing
public import Mathlib.Dynamics.Ergodic.Ergodic
public import HermiteSobolev.Mixing.Generators
public import HermiteSobolev.Symmetry.DualActions
public import PathLaws.Brownian.DriftedLawsAux

@[expose] public section

noncomputable section

open MeasureTheory Filter PathLaws HermiteSobolev
open scoped Topology

namespace KPZErgodicity

/-- The canonical spatial shift and Brownian reanchor preserve their original product law.
This is the preservation step accompanying `canonical_generator_mixing`,
`brownian_reanchor_measurePreserving`, and `ErgodicTheory.tendsto_prod_inter_preimage`;
see `runs/KM-PROVE-BROWNIAN-EXIT/spatial-approach.md`. -/
theorem stationary_product_measurePreserving
    (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
    (P : CanonicalMeasure ι) (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : is_two_sided_brownian_with_drift (fun B => B) BM 1 0) :
    MeasurePreserving
      (fun p : HDual × C(ℝ, ℝ) =>
        (dualSymmetry R (.shift 0 1) p.1, reanchorPath 1 p.2))
      (P.val.prod BM) (P.val.prod BM) := by
  -- Identify the dual action with the canonical automorphism and use its original law.
  obtain ⟨G, hG, _⟩ := TestActions.exists_unique_dualAutomorphisms ι U R
  have hθ : (G (.shift 0 1) : HDual → HDual) = dualSymmetry R (.shift 0 1) := by
    exact congrArg (fun f : HDual →L[ℝ] HDual => (f : HDual → HDual)) (hG _)
  have hP := generated_dual_group_measurePreserving ι U R P G hG
    (G (.shift 0 1)).toHomeomorph (Subgroup.subset_closure (Set.mem_range_self _))
  -- The zero-drift equivalence supplies the standard Brownian law.
  have hB : IsTwoSidedBrownianReal (fun B => B) BM :=
    (isTwoSidedBrownianReal_iff_drift_one_zero_provider BM (fun B => B)).mpr hBM
  let : IsProbabilityMeasure P.val := P.property.1
  have hprod := hP.prod (brownian_reanchor_measurePreserving BM hB 1)
  change MeasurePreserving (fun p : HDual × C(ℝ, ℝ) =>
    (G (.shift 0 1) p.1, reanchorPath 1 p.2)) (P.val.prod BM) (P.val.prod BM) at hprod
  rw [hθ] at hprod
  exact hprod

private theorem canonical_shift_mixing_original
    (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
    (P : CanonicalMeasure ι) :
    ∀ A B : Set HDual, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n : ℕ => P.val.real
        (A ∩ (dualSymmetry R (.shift 0 1))^[n] ⁻¹' B))
        atTop (𝓝 (P.val.real A * P.val.real B)) := by
  intro A B hA hB
  let : IsProbabilityMeasure P.val := P.property.1
  obtain ⟨G, hG, _⟩ := TestActions.exists_unique_dualAutomorphisms ι U R
  have hθ : (G (.shift 0 1) : HDual → HDual) = dualSymmetry R (.shift 0 1) :=
    congrArg (fun f : HDual →L[ℝ] HDual => (f : HDual → HDual)) (hG _)
  -- Original Borel events are measurable in the completion.
  have hlim := (canonical_generator_mixing ι U R P G hG).1 0 1 (by simp) |>.2.2 A B
    hA.nullMeasurableSet hB.nullMeasurableSet
  -- The completed measure agrees with the original measure on these events.
  change Tendsto (fun n : ℕ => P.val.completion
    (A ∩ (G (.shift 0 1))^[n] ⁻¹' B)) atTop
      (𝓝 (P.val.completion A * P.val.completion B)) at hlim
  simp only [Measure.completion_apply, hθ] at hlim
  have hr := (ENNReal.tendsto_toReal
    (ENNReal.mul_ne_top (measure_ne_top P.val A) (measure_ne_top P.val B))).comp hlim
  change Tendsto (fun n : ℕ => (P.val
    (A ∩ (dualSymmetry R (.shift 0 1))^[n] ⁻¹' B)).toReal) atTop
    (𝓝 ((P.val A * P.val B).toReal)) at hr
  simpa only [ENNReal.toReal_mul, Measure.real] using hr

/-- The stationary product shift has strong correlations on the original Borel product.
This combines `canonical_generator_mixing`, `brownian_unit_reanchor_mixing`, and
`ErgodicTheory.tendsto_prod_inter_preimage`; see
`runs/KM-PROVE-BROWNIAN-EXIT/spatial-approach.md`. -/
theorem stationary_product_mixing
    (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
    (P : CanonicalMeasure ι) (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : is_two_sided_brownian_with_drift (fun B => B) BM 1 0) :
    ∀ A B : Set (HDual × C(ℝ, ℝ)), MeasurableSet A → MeasurableSet B →
      Tendsto (fun n : ℕ => (P.val.prod BM).real
        (A ∩ (fun p : HDual × C(ℝ, ℝ) =>
          (dualSymmetry R (.shift 0 1) p.1, reanchorPath 1 p.2))^[n] ⁻¹' B))
        atTop (𝓝 ((P.val.prod BM).real A * (P.val.prod BM).real B)) := by
  let : IsProbabilityMeasure P.val := P.property.1
  obtain ⟨G, hG, _⟩ := TestActions.exists_unique_dualAutomorphisms ι U R
  have hθ : (G (.shift 0 1) : HDual → HDual) = dualSymmetry R (.shift 0 1) :=
    congrArg (fun f : HDual →L[ℝ] HDual => (f : HDual → HDual)) (hG _)
  have hP := generated_dual_group_measurePreserving ι U R P G hG
    (G (.shift 0 1)).toHomeomorph (Subgroup.subset_closure (Set.mem_range_self _))
  change MeasurePreserving (G (.shift 0 1) : HDual → HDual) P.val P.val at hP
  rw [hθ] at hP
  have hB : IsTwoSidedBrownianReal (fun B => B) BM :=
    (isTwoSidedBrownianReal_iff_drift_one_zero_provider BM (fun B => B)).mpr hBM
  -- Apply product mixing to the iterates of the two preserved factors.
  have hm := ErgodicTheory.tendsto_prod_inter_preimage P.val BM
    (fun n : ℕ => (dualSymmetry R (.shift 0 1))^[n])
    (fun n : ℕ => (reanchorPath 1)^[n]) atTop
    (fun n => hP.iterate n)
    (fun n => (brownian_reanchor_measurePreserving BM hB 1).iterate n)
    (canonical_shift_mixing_original ι U R P) (brownian_unit_reanchor_mixing BM hB)
  intro A B hA hBset
  -- Product iterates are the paired iterates of the two factors.
  have hit (n : ℕ) :
      (fun p : HDual × C(ℝ, ℝ) =>
        (dualSymmetry R (.shift 0 1) p.1, reanchorPath 1 p.2))^[n] =
      (fun p => ((dualSymmetry R (.shift 0 1))^[n] p.1, (reanchorPath 1)^[n] p.2)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ, ih, Function.iterate_succ, Function.iterate_succ]
      rfl
  simpa only [hit] using hm A B hA hBset

/-- The stationary product shift is ergodic for the original Borel product law.
This is the zero–one consequence of `canonical_generator_mixing`,
`brownian_unit_reanchor_mixing`, and `ErgodicTheory.tendsto_prod_inter_preimage`;
see `runs/KM-PROVE-BROWNIAN-EXIT/spatial-approach.md`. -/
theorem stationary_product_ergodic
    (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
    (P : CanonicalMeasure ι) (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : is_two_sided_brownian_with_drift (fun B => B) BM 1 0) :
    Ergodic (fun p : HDual × C(ℝ, ℝ) =>
      (dualSymmetry R (.shift 0 1) p.1, reanchorPath 1 p.2)) (P.val.prod BM) := by
  let : IsProbabilityMeasure P.val := P.property.1
  refine ⟨stationary_product_measurePreserving ι U R P BM hBM, ⟨?_⟩⟩
  intro A hA hinv
  -- Invariance makes every self-correlation equal the event probability.
  have hlim := stationary_product_mixing ι U R P BM hBM A A hA hA
  have hin (n : ℕ) :
      (fun p : HDual × C(ℝ, ℝ) =>
        (dualSymmetry R (.shift 0 1) p.1, reanchorPath 1 p.2))^[n] ⁻¹' A = A :=
    Function.IsFixedPt.preimage_iterate hinv n
  simp only [hin, Set.inter_self] at hlim
  have heq : (P.val.prod BM).real A = (P.val.prod BM).real A * (P.val.prod BM).real A :=
    tendsto_nhds_unique tendsto_const_nhds hlim
  have hz : (P.val.prod BM).real A = 0 ∨ (P.val.prod BM).real A = 1 := by
    have : (P.val.prod BM).real A * ((P.val.prod BM).real A - 1) = 0 := by nlinarith [heq]
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  -- A probability-zero event or its probability-zero complement is almost constant.
  rw [eventuallyEmptyOrUniv_iff']
  rcases hz with hz | ho
  · left
    exact ae_eq_empty.mpr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz)
  · right
    apply ae_eq_univ.mpr
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    have hc := measureReal_add_measureReal_compl (μ := P.val.prod BM) hA
    simp only [probReal_univ] at hc
    linarith

end KPZErgodicity
