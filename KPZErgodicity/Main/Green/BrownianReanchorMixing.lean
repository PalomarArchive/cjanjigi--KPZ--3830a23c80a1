module

public import KPZErgodicity.Main.Green.BrownianSpatialIncrementBlocks
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Measure.MeasuredSets

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws Filter
open scoped symmDiff Topology

noncomputable section

namespace KPZErgodicity

/-- The Brownian reanchor law `brownian_reanchor_path_map_eq` gives a
measure-preserving unit shift, as in `runs/KM-PROVE-BROWNIAN-SPATIAL-MIXING/plan.md`. -/
theorem brownian_reanchor_measurePreserving
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : IsTwoSidedBrownianReal (fun w => w) BM) (a : ℝ) :
    MeasurePreserving (reanchorPath a) BM BM := by
  -- Continuity supplies measurability, and the Brownian reanchor law preserves BM.
  refine ⟨(continuous_reanchorPath_provider a).measurable, ?_⟩
  simpa using brownian_reanchor_path_map_eq hBM a

/-- The iterate of the unit reanchor agrees almost surely with the explicit
shift, using the pinning in `IsTwoSidedBrownianReal.aemeasurable_and_zero_provider`
and the reanchor definition, as in `runs/KM-PROVE-BROWNIAN-SPATIAL-MIXING/plan.md`. -/
theorem brownian_reanchor_iterate_ae
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : IsTwoSidedBrownianReal (fun w => w) BM) (n : ℕ) :
    ∀ᵐ w ∂BM, (reanchorPath 1)^[n] w = reanchorPath (n : ℝ) w := by
  -- Work on the full-measure set where Brownian paths are pinned at zero.
  filter_upwards [hBM.aemeasurable_and_zero_provider.2] with w hw
  induction n with
  | zero =>
    -- At zero iterates, pinning makes reanchoring at zero the identity path.
    ext x
    simp [reanchorPath, hw]
  | succ n ih =>
    -- Apply the induction hypothesis and combine the two explicit shifts.
    rw [Function.iterate_succ_apply', ih]
    ext x
    simp only [reanchorPath, ContinuousMap.coe_mk, Nat.cast_succ]
    have h : x + 1 + (n : ℝ) = x + ((n : ℝ) + 1) := by ring
    have h1 : 1 + (n : ℝ) = (n : ℝ) + 1 := by ring
    rw [h, h1]
    ring

/-- Finite path evaluations and the evaluations after a separated reanchor are
independent. This follows from `brownian_spatial_increment_blocks_indep` and
`IsTwoSidedBrownianReal.aemeasurable_and_zero_provider`, as in
`runs/KM-PROVE-BROWNIAN-SPATIAL-MIXING/plan.md`. -/
theorem brownian_separated_evaluations_indep
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : IsTwoSidedBrownianReal (fun w => w) BM)
    {p q : ℕ} {R a : ℝ} (hR : 0 ≤ R) (ha : 2 * R ≤ a)
    (s : Fin p → ℝ) (t : Fin q → ℝ)
    (hs : ∀ i, s i ∈ Set.Icc (-R) R) (ht : ∀ j, t j ∈ Set.Icc (-R) R) :
    IndepFun (fun w i => w (s i))
      (fun w j => reanchorPath a w (t j)) BM := by
  let s₀ : Fin (p + 1) → ℝ := Fin.snoc s 0
  let t₀ : Fin (q + 1) → ℝ := Fin.snoc t 0
  -- The appended origin lies in the common interval along with every coordinate.
  have hs₀ : ∀ i, s₀ i ∈ Set.Icc (-R) R := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [s₀] using (show (0 : ℝ) ∈ Set.Icc (-R) R from ⟨neg_nonpos.mpr hR, hR⟩)
    · simpa [s₀] using hs j
  have ht₀ : ∀ i, t₀ i ∈ Set.Icc (-R) R := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [t₀] using (show (0 : ℝ) ∈ Set.Icc (-R) R from ⟨neg_nonpos.mpr hR, hR⟩)
    · simpa [t₀] using ht j
  -- Include zero in each increment vector, then subtract its component.
  have hblocks := brownian_spatial_increment_blocks_indep hBM hR ha s₀ t₀ hs₀ ht₀
  let F : (Fin (p + 1) → ℝ) → (Fin p → ℝ) :=
    fun v i => v i.castSucc - v (Fin.last p)
  let G : (Fin (q + 1) → ℝ) → (Fin q → ℝ) :=
    fun v i => v i.castSucc - v (Fin.last q)
  have hF : Measurable F := by
    apply Measurable.of_eval
    intro i
    exact (measurable_pi_apply i.castSucc).sub (measurable_pi_apply (Fin.last p))
  have hG : Measurable G := by
    apply Measurable.of_eval
    intro i
    exact (measurable_pi_apply i.castSucc).sub (measurable_pi_apply (Fin.last q))
  -- Subtracting the appended zero evaluation recovers each path value from increments.
  refine (hblocks.comp hF hG).congr ?_ ?_
  · filter_upwards [hBM.aemeasurable_and_zero_provider.2] with w hw
    funext i
    simp only [Function.comp_apply, F, s₀, Fin.snoc_castSucc, Fin.snoc_last, hw]
    ring
  · filter_upwards [] with w
    funext i
    simp only [Function.comp_apply, G, t₀, Fin.snoc_castSucc, Fin.snoc_last,
      add_zero, reanchorPath, ContinuousMap.coe_mk, add_comm]
    ring

/-- For separated finite evaluation cylinders, the intersection factorizes.
This is the cylinder step of `brownian_spatial_increment_blocks_indep` and
`brownian_reanchor_path_map_eq` in
`runs/KM-PROVE-BROWNIAN-SPATIAL-MIXING/plan.md`. -/
theorem brownian_separated_cylinders
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : IsTwoSidedBrownianReal (fun w => w) BM)
    {p q : ℕ} {R a : ℝ} (hR : 0 ≤ R) (ha : 2 * R ≤ a)
    (s : Fin p → ℝ) (t : Fin q → ℝ)
    (hs : ∀ i, s i ∈ Set.Icc (-R) R) (ht : ∀ j, t j ∈ Set.Icc (-R) R)
    (S : Set (Fin p → ℝ)) (U : Set (Fin q → ℝ))
    (hS : MeasurableSet S) (hU : MeasurableSet U) :
    BM.real ((fun w : C(ℝ, ℝ) => fun i => w (s i)) ⁻¹' S ∩
      (reanchorPath a) ⁻¹' ((fun w : C(ℝ, ℝ) => fun j => w (t j)) ⁻¹' U)) =
      BM.real ((fun w : C(ℝ, ℝ) => fun i => w (s i)) ⁻¹' S) *
      BM.real ((fun w : C(ℝ, ℝ) => fun j => w (t j)) ⁻¹' U) := by
  -- Evaluation measurability makes law preservation applicable to the shifted cylinder.
  have hmeas : Measurable (fun w : C(ℝ, ℝ) => fun j => w (t j)) := by
    apply Measurable.of_eval
    intro j
    exact (continuous_eval_const (t j)).measurable
  have hshift := (brownian_reanchor_measurePreserving BM hBM a).measure_preimage
    ((hmeas hU).nullMeasurableSet)
  -- Reanchor law invariance replaces the shifted cylinder probability by its unshifted value.
  have hind := (brownian_separated_evaluations_indep BM hBM hR ha s t hs ht).measure_inter_preimage_eq_mul S U hS hU
  change BM.real _ = BM.real _ * BM.real _
  rw [Measure.real, Measure.real, Measure.real, ← ENNReal.toReal_mul]
  congr 1
  exact hind.trans (congrArg _ hshift)

/-- Finite evaluation cylinders are eventually exactly independent under
positive integer reanchoring, by `brownian_spatial_increment_blocks_indep`
and `brownian_reanchor_path_map_eq`; see
`runs/KM-PROVE-BROWNIAN-SPATIAL-MIXING/plan.md`. -/
theorem brownian_cylinders_eventually_independent
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : IsTwoSidedBrownianReal (fun w => w) BM)
    {p q : ℕ} (s : Fin p → ℝ) (t : Fin q → ℝ)
    (S : Set (Fin p → ℝ)) (U : Set (Fin q → ℝ))
    (hS : MeasurableSet S) (hU : MeasurableSet U) :
    ∀ᶠ n : ℕ in Filter.atTop,
      BM.real ((fun w : C(ℝ, ℝ) => fun i => w (s i)) ⁻¹' S ∩
        reanchorPath (n : ℝ) ⁻¹' ((fun w : C(ℝ, ℝ) => fun j => w (t j)) ⁻¹' U)) =
      BM.real ((fun w : C(ℝ, ℝ) => fun i => w (s i)) ⁻¹' S) *
        BM.real ((fun w : C(ℝ, ℝ) => fun j => w (t j)) ⁻¹' U) := by
  -- A common radius contains zero and every evaluation coordinate.
  let f : Fin p ⊕ Fin q → ℝ := Sum.elim (fun i => |s i|) (fun j => |t j|)
  obtain ⟨r, hr⟩ := (Set.finite_range f).bddAbove
  let R := max 0 r
  have hR : 0 ≤ R := le_max_left _ _
  have hs : ∀ i, s i ∈ Set.Icc (-R) R := by
    intro i
    have hi : |s i| ≤ R := (hr ⟨Sum.inl i, rfl⟩).trans (le_max_right _ _)
    exact ⟨(abs_le.mp hi).1, (abs_le.mp hi).2⟩
  have ht : ∀ j, t j ∈ Set.Icc (-R) R := by
    intro j
    have hj : |t j| ≤ R := (hr ⟨Sum.inr j, rfl⟩).trans (le_max_right _ _)
    exact ⟨(abs_le.mp hj).1, (abs_le.mp hj).2⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * R)
  -- Every larger integer shift separates the two coordinate windows.
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  apply brownian_separated_cylinders BM hBM hR _ s t hs ht S U hS hU
  exact hN.trans (Nat.cast_le.mpr hn)

/-- Rational evaluations generate the compact-open Borel field on full
continuous path space, by `ContinuousMap.borel_eq_iSup_comap_eval`, as in
`runs/KM-PROVE-BROWNIAN-SPATIAL-MIXING/plan.md`. -/
theorem brownian_path_borel_rational_evaluations :
    borel C(ℝ, ℝ) = ⨆ q : ℚ, MeasurableSpace.comap
      (fun w : C(ℝ, ℝ) => w (q : ℝ)) (borel ℝ) := by
  rw [ContinuousMap.borel_eq_iSup_comap_eval]
  apply le_antisymm
  -- Approximate each real evaluation coordinate by rational evaluations and use continuity.
  · refine iSup_le fun x => ?_
    rw [← measurable_iff_comap_le]
    let : MeasurableSpace C(ℝ, ℝ) := ⨆ q : ℚ, MeasurableSpace.comap
      (fun w : C(ℝ, ℝ) => w (q : ℝ)) (borel ℝ)
    obtain ⟨u, _, _, hu⟩ := Real.exists_seq_rat_strictMono_tendsto x
    apply measurable_of_tendsto_metrizable (f := fun (n : ℕ) (w : C(ℝ, ℝ)) => w (u n : ℝ))
    · intro n
      apply measurable_iff_comap_le.mpr
      exact le_iSup (fun q : ℚ => MeasurableSpace.comap
        (fun w : C(ℝ, ℝ) => w (q : ℝ)) (borel ℝ)) (u n)
    · apply tendsto_pi_nhds.mpr
      intro w
      exact w.continuous.continuousAt.tendsto.comp hu
  -- Each rational coordinate is already among the real evaluation coordinates.
  · refine iSup_le fun q => ?_
    exact le_iSup (fun x : ℝ => MeasurableSpace.comap
      (fun w : C(ℝ, ℝ) => w x) (borel ℝ)) (q : ℝ)

private def rationalPathCylinders : Set (Set C(ℝ, ℝ)) :=
  (Set.preimage (fun w : C(ℝ, ℝ) => fun q : ℚ => w (q : ℝ))) ''
    (measurableCylinders (fun _ : ℚ => ℝ))

private theorem rationalPathCylinders_ring : IsSetRing rationalPathCylinders := by
  -- Empty sets, unions, and differences pull back from the corresponding cylinders.
  constructor
  · exact ⟨∅, empty_mem_measurableCylinders _, Set.preimage_empty⟩
  · rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    exact ⟨s ∪ t, union_mem_measurableCylinders hs ht, Set.preimage_union⟩
  · rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    exact ⟨s \ t, sdiff_mem_measurableCylinders hs ht, Set.preimage_sdiff _ _ _⟩

private theorem rationalPathCylinders_generate :
    (inferInstance : MeasurableSpace C(ℝ, ℝ)) =
      MeasurableSpace.generateFrom rationalPathCylinders := by
  -- Identify the generated field with the comap of the product field on rational values.
  rw [show (inferInstance : MeasurableSpace C(ℝ, ℝ)) = borel C(ℝ, ℝ) from rfl,
    brownian_path_borel_rational_evaluations]
  calc
    _ = MeasurableSpace.comap (fun w : C(ℝ, ℝ) => fun q : ℚ => w (q : ℝ))
        (MeasurableSpace.pi : MeasurableSpace (ℚ → ℝ)) := by
      rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      simp only [MeasurableSpace.comap_comp, Function.comp_def, BorelSpace.measurable_eq]
    _ = _ := by
      rw [← generateFrom_measurableCylinders, MeasurableSpace.comap_generateFrom]
      rfl

private theorem rationalPathCylinders_eventually
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : IsTwoSidedBrownianReal (fun w => w) BM)
    {A B : Set C(ℝ, ℝ)} (hA : A ∈ rationalPathCylinders)
    (hB : B ∈ rationalPathCylinders) :
    ∀ᶠ n : ℕ in Filter.atTop, BM.real (A ∩ reanchorPath (n : ℝ) ⁻¹' B) =
      BM.real A * BM.real B := by
  -- Reindex each finite cylinder's coordinate family by a finite type before applying mixing.
  obtain ⟨A', hA', rfl⟩ := hA
  obtain ⟨B', hB', rfl⟩ := hB
  obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders A').mp hA'
  obtain ⟨J, U, hU, rfl⟩ := (mem_measurableCylinders B').mp hB'
  let e := Fintype.equivFin I
  let f := Fintype.equivFin J
  let s : Fin (Fintype.card I) → ℝ := fun i => ((e.symm i).val : ℝ)
  let t : Fin (Fintype.card J) → ℝ := fun j => ((f.symm j).val : ℝ)
  let S' : Set (Fin (Fintype.card I) → ℝ) := (fun v i => v (e i)) ⁻¹' S
  let U' : Set (Fin (Fintype.card J) → ℝ) := (fun v i => v (f i)) ⁻¹' U
  have hS' : MeasurableSet S' := hS.preimage (Measurable.of_eval fun i => measurable_pi_apply (e i))
  have hU' : MeasurableSet U' := hU.preimage (Measurable.of_eval fun i => measurable_pi_apply (f i))
  have hevent := brownian_cylinders_eventually_independent BM hBM s t S' U' hS' hU'
  have hsetA : (fun w : C(ℝ, ℝ) => fun q : ℚ => w (q : ℝ)) ⁻¹' cylinder I S =
      (fun w : C(ℝ, ℝ) => fun i => w (s i)) ⁻¹' S' := by
    ext w
    simp [S', s, cylinder, Finset.restrict_def]
  have hsetB : (fun w : C(ℝ, ℝ) => fun q : ℚ => w (q : ℝ)) ⁻¹' cylinder J U =
      (fun w : C(ℝ, ℝ) => fun j => w (t j)) ⁻¹' U' := by
    ext w
    simp [U', t, cylinder, Finset.restrict_def]
  rw [hsetA, hsetB]
  exact hevent

private theorem rationalPathCylinders_approx
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    {A : Set C(ℝ, ℝ)} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ∈ rationalPathCylinders, MeasurableSet C ∧ BM.real (C ∆ A) < ε := by
  have huniv : Set.univ ∈ rationalPathCylinders :=
    ⟨Set.univ, univ_mem_measurableCylinders _, Set.preimage_univ⟩
  have hcover : ∃ D : Set (Set C(ℝ, ℝ)), D.Countable ∧
      D ⊆ rationalPathCylinders ∧ BM (⋃₀ D)ᶜ = 0 := by
    refine ⟨{Set.univ}, Set.countable_singleton _, ?_, ?_⟩
    · simpa using huniv
    · simp
  -- Apply the generating-ring approximation theorem to obtain a close rational cylinder.
  obtain ⟨C, hC, hdist⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    rationalPathCylinders_ring hcover rationalPathCylinders_generate hA
    (ENNReal.ofReal_pos.mpr hε)
  refine ⟨C, hC, ?_, ?_⟩
  · obtain ⟨s, hs, rfl⟩ := hC
    exact (Measurable.of_eval fun q : ℚ => ContinuousMap.measurable_eval (q : ℝ)) (MeasurableSet.of_mem_measurableCylinders hs)
  · change (BM (C ∆ A)).toReal < ε
    have := ENNReal.toReal_lt_toReal (measure_ne_top BM (C ∆ A)) ENNReal.ofReal_ne_top |>.2 hdist
    simpa [ENNReal.toReal_ofReal hε.le] using this

private theorem measure_inter_change_left
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    {A C X : Set C(ℝ, ℝ)}
    (hA : MeasurableSet A) (hC : MeasurableSet C) (hX : MeasurableSet X) :
    |BM.real (A ∩ X) - BM.real (C ∩ X)| ≤ BM.real (C ∆ A) := by
  -- The intersection symmetric difference is contained in the event symmetric difference.
  calc
    _ ≤ BM.real ((A ∩ X) ∆ (C ∩ X)) :=
      abs_measureReal_sub_le_measureReal_symmDiff (hA.inter hX).nullMeasurableSet
        (hC.inter hX).nullMeasurableSet
    _ ≤ BM.real (C ∆ A) := by
      refine measureReal_mono ?_ (measure_ne_top BM _)
      intro w hw
      simp only [Set.mem_symmDiff, Set.mem_inter_iff] at hw ⊢
      tauto

private theorem measure_inter_change_right
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : IsTwoSidedBrownianReal (fun w => w) BM)
    {C B D : Set C(ℝ, ℝ)} (hC : MeasurableSet C)
    (hB : MeasurableSet B) (hD : MeasurableSet D) (n : ℕ) :
    |BM.real (C ∩ reanchorPath (n : ℝ) ⁻¹' B) -
      BM.real (C ∩ reanchorPath (n : ℝ) ⁻¹' D)| ≤ BM.real (D ∆ B) := by
  have hT := brownian_reanchor_measurePreserving BM hBM (n : ℝ)
  -- Preservation makes the shifted symmetric-difference error equal to the original one, uniformly in n.
  have hpre := hT.measure_preimage (hD.symmDiff hB).nullMeasurableSet
  calc
    _ = |BM.real (reanchorPath (n : ℝ) ⁻¹' B ∩ C) -
      BM.real (reanchorPath (n : ℝ) ⁻¹' D ∩ C)| := by rw [Set.inter_comm C, Set.inter_comm C]
    _ ≤ BM.real ((reanchorPath (n : ℝ) ⁻¹' D) ∆ (reanchorPath (n : ℝ) ⁻¹' B)) :=
      measure_inter_change_left BM (hT.measurable hB) (hT.measurable hD) hC
    _ = BM.real (D ∆ B) := by
      rw [← Set.preimage_symmDiff]
      exact congrArg ENNReal.toReal hpre

/-- Brownian reanchoring is mixing for Borel path events. The finite-block
independence `brownian_spatial_increment_blocks_indep` and law invariance
`brownian_reanchor_path_map_eq` give the cylinder step, extended by measure
approximation as in `runs/KM-PROVE-BROWNIAN-SPATIAL-MIXING/plan.md`. -/
theorem brownian_reanchor_mixing
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : IsTwoSidedBrownianReal (fun w => w) BM) :
    ∀ A B : Set C(ℝ, ℝ), MeasurableSet A → MeasurableSet B →
      Filter.Tendsto (fun n : ℕ => BM.real (A ∩ reanchorPath (n : ℝ) ⁻¹' B))
        Filter.atTop (𝓝 (BM.real A * BM.real B)) := by
  intro A B hA hB
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  -- Approximate each event separately in symmetric-difference measure.
  obtain ⟨C, hCr, hC, hCa⟩ := rationalPathCylinders_approx BM hA (show 0 < ε / 8 by positivity)
  obtain ⟨D, hDr, hD, hDb⟩ := rationalPathCylinders_approx BM hB (show 0 < ε / 8 by positivity)
  -- The two event errors and the two marginal errors are bounded by the summed approximation errors.
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (rationalPathCylinders_eventually BM hBM hCr hDr)
  refine ⟨N, fun n hn => ?_⟩
  have hT := brownian_reanchor_measurePreserving BM hBM (n : ℝ)
  have hfirst := measure_inter_change_left BM hA hC (hT.measurable hB)
  have hsecond := measure_inter_change_right BM hBM hC hB hD n
  have ha := abs_measureReal_sub_le_measureReal_symmDiff (μ := BM)
    hC.nullMeasurableSet hA.nullMeasurableSet
  have hb := abs_measureReal_sub_le_measureReal_symmDiff (μ := BM)
    hD.nullMeasurableSet hB.nullMeasurableSet
  have ha0 := measureReal_nonneg (μ := BM) (s := A)
  have ha1 : BM.real A ≤ 1 := measureReal_le_one
  have hd0 := measureReal_nonneg (μ := BM) (s := D)
  have hd1 : BM.real D ≤ 1 := measureReal_le_one
  have hprod : |BM.real A * BM.real B - BM.real C * BM.real D| ≤
      BM.real (C ∆ A) + BM.real (D ∆ B) := by
    -- Expand the product difference and bound each factor using probabilities at most one.
    calc
      _ = |BM.real A * (BM.real B - BM.real D) +
          (BM.real A - BM.real C) * BM.real D| := by congr 1; ring
      _ ≤ |BM.real A * (BM.real B - BM.real D)| +
          |(BM.real A - BM.real C) * BM.real D| := abs_add_le _ _
      _ ≤ |BM.real B - BM.real D| + |BM.real A - BM.real C| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hd0]
        exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) ha1)
          (mul_le_of_le_one_right (abs_nonneg _) hd1)
      _ ≤ _ := by rw [abs_sub_comm (BM.real B), abs_sub_comm (BM.real A)]; linarith
  have htriangle := abs_sub_le (BM.real (A ∩ reanchorPath (n : ℝ) ⁻¹' B))
    (BM.real (C ∩ reanchorPath (n : ℝ) ⁻¹' B)) (BM.real C * BM.real D)
  have hfinal := abs_sub_le (BM.real (A ∩ reanchorPath (n : ℝ) ⁻¹' B))
    (BM.real C * BM.real D) (BM.real A * BM.real B)
  rw [hN n hn] at hsecond
  -- The triangle inequality combines both intersection errors with the cylinder factorization.
  rw [abs_sub_comm (BM.real C * BM.real D)] at hfinal
  rw [Real.dist_eq]
  linarith

/-- Iterates of the unit Brownian reanchor are mixing. This is the iterate
form of the cylinder argument from `brownian_spatial_increment_blocks_indep`,
with `brownian_reanchor_path_map_eq` and
`runs/KM-PROVE-BROWNIAN-SPATIAL-MIXING/plan.md`. -/
theorem brownian_unit_reanchor_mixing
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : IsTwoSidedBrownianReal (fun w => w) BM) :
    ∀ A B : Set C(ℝ, ℝ), MeasurableSet A → MeasurableSet B →
      Tendsto (fun n : ℕ => BM.real (A ∩ (reanchorPath 1)^[n] ⁻¹' B))
        atTop (𝓝 (BM.real A * BM.real B)) := by
  intro A B hA hB
  have heq (n : ℕ) : BM.real (A ∩ (reanchorPath 1)^[n] ⁻¹' B) =
      BM.real (A ∩ reanchorPath (n : ℝ) ⁻¹' B) := by
    -- Almost-everywhere equality of iterates transfers the intersection correlation under BM.
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [brownian_reanchor_iterate_ae BM hBM n] with w hw
    simp only [Set.mem_inter_iff, Set.mem_preimage, hw]
  exact (brownian_reanchor_mixing BM hBM A B hA hB).congr'
    (Filter.Eventually.of_forall fun n => (heq n).symm)

end KPZErgodicity
