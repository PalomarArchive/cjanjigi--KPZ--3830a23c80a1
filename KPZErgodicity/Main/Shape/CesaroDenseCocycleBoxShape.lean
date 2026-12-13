module

public import KPZErgodicity.Main.Shape.CesaroTwoSidedTemporalShape
public import KPZErgodicity.Main.Shape.CesaroDenseSpatialShape
public import KPZErgodicity.Main.Shape.CesaroUniformCellError
public import KPZErgodicity.AppendixB.Provider.CocycleShape
public import HermiteSobolev.Symmetry.ShiftGroupLaws
public import KPZErgodicity.Frozen.Main.CocycleShape.CocycleExpandingBoxError

@[expose] public section

namespace KPZErgodicity

private theorem measurable_unit_cell_sup_borel
    {Ω : Type*} [MeasurableSpace Ω] {D : Set ℝ} (lam : D) :
    Measurable (fun p : ExtendedSpace Ω D => cesaroUnitCellSup p lam) := by
  -- The restriction to the compact future cell is a measurable continuous-map readout.
  let : LocallyCompactSpace (Set.Ici (0 : ℝ)) := isClosed_Ici.locallyCompactSpace
  have hr : Measurable (fun p : ExtendedSpace Ω D =>
      (extendedFutureRestriction D 0 p).2 lam) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro q
    change Measurable (fun p : ExtendedSpace Ω D =>
      p.2 lam ((q.1.1.1, q.1.2), (q.2.1.1, q.2.2)))
    exact (ContinuousMap.measurable_eval _).comp ((measurable_pi_apply lam).comp measurable_snd)
  have hread : Continuous cesaroUnitCellReadout := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : FutureGreenCocycle 0 × CesaroUnitCell =>
      z.1.2 ((⟨0, le_rfl⟩, 0), (⟨z.2.1.1, z.2.1.2.1⟩, z.2.2.1)))
    exact continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk (by fun_prop))
  exact hread.norm.measurable.comp (measurable_const.prodMk hr)

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal BigOperators

private theorem extended_translation_zero_add
    {ι : HermiteSobolev.Inclusion} {A : HermiteSobolev.L2Actions}
    (R : HermiteSobolev.TestActions ι A) (D : Set ℝ) :
    (∀ p, extendedTranslation R D 0 0 p = p) ∧
      ∀ s y t z p, extendedTranslation R D s y (extendedTranslation R D t z p) =
        extendedTranslation R D (s + t) (y + z) p := by
  -- Use the dual shift group law on the noise coordinate.
  obtain ⟨G, hG, _⟩ := HermiteSobolev.TestActions.exists_unique_dualAutomorphisms ι A R
  have hg := HermiteSobolev.dual_shift_zero_add ι A R G hG
  have heq (q : HermiteSobolev.Symmetry) (v : HermiteSobolev.HDual) :
      HermiteSobolev.dualSymmetry R q v = G q v := by
    change (HermiteSobolev.dualSymmetry R q) v = (G q).toContinuousLinearMap v
    rw [hG]
  constructor
  · intro p
    apply Prod.ext
    · simpa only [extendedTranslation, heq] using hg.1 p.1
    -- On the path coordinate, translation adds to each endpoint.
    · funext lam
      apply ContinuousMap.ext
      intro q
      simp only [extendedTranslation, ContinuousMap.coe_mk, zero_add, Prod.mk.eta]
  · intro s y t z p
    apply Prod.ext
    · simp only [extendedTranslation, heq]
      exact (hg.2 s y t z p.1).symm
    · funext lam
      apply ContinuousMap.ext
      intro q
      simp only [extendedTranslation, ContinuousMap.coe_mk, add_assoc, add_left_comm]

private noncomputable def cesaro_lattice_action
    {ι : HermiteSobolev.Inclusion} {A : HermiteSobolev.L2Actions}
    (R : HermiteSobolev.TestActions ι A) (D : Set ℝ) [Countable D] :
    AppendixB.LatticeAction 2 (ExtendedSpace HermiteSobolev.HDual D) := by
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  exact {
  shift := fun z =>
    { toFun := extendedTranslation R D (z 0) (z 1)
      invFun := extendedTranslation R D (-(z 0 : ℝ)) (-(z 1 : ℝ))
      left_inv := by
        intro p
        rw [(extended_translation_zero_add R D).2]
        simpa only [neg_add_cancel] using (extended_translation_zero_add R D).1 p
      right_inv := by
        intro p
        rw [(extended_translation_zero_add R D).2]
        simpa only [add_neg_cancel] using (extended_translation_zero_add R D).1 p
      measurable_toFun := (continuous_extendedTranslation R D _ _).measurable
      measurable_invFun := (continuous_extendedTranslation R D _ _).measurable }
  shift_zero := by
    intro p
    change extendedTranslation R D ((0 : AppendixB.Lattice 2) 0)
      ((0 : AppendixB.Lattice 2) 1) p = p
    simpa only [Pi.zero_apply, Int.cast_zero] using (extended_translation_zero_add R D).1 p
  shift_add := by
    intro z w p
    change extendedTranslation R D (z 0) (z 1)
      (extendedTranslation R D (w 0) (w 1) p) =
      extendedTranslation R D ((z + w) 0) ((z + w) 1) p
    simpa only [Pi.add_apply, Int.cast_add] using
      (extended_translation_zero_add R D).2 (z 0) (z 1) (w 0) (w 1) p }

private def cesaro_appendix_cocycle {D : Set ℝ} (lam : D)
    (p : ExtendedSpace HermiteSobolev.HDual D) (x y : AppendixB.Space 2) : ℝ :=
  extendedBusemann p lam ((x 0, x 1), (y 0, y 1))

private theorem cesaro_lattice_covariant
    {ι : HermiteSobolev.Inclusion} {A : HermiteSobolev.L2Actions}
    (R : HermiteSobolev.TestActions ι A) (D : Set ℝ) [Countable D]
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D)) [IsProbabilityMeasure ν]
    (lam : D) : AppendixB.is_shift_covariant ν (cesaro_lattice_action R D)
      (cesaro_appendix_cocycle lam) := by
  -- The path coordinate of a literal translation shifts both endpoints.
  refine ⟨Set.univ, MeasurableSet.univ, measure_univ, ?_⟩
  intro p _ x y z
  change p.2 lam ((x 0 + (z 0 : ℝ), x 1 + (z 1 : ℝ)),
      (y 0 + (z 0 : ℝ), y 1 + (z 1 : ℝ))) =
    p.2 lam (((z 0 : ℝ) + x 0, (z 1 : ℝ) + x 1),
      ((z 0 : ℝ) + y 0, (z 1 : ℝ) + y 1))
  simp only [add_comm]

private theorem original_translation_preserves
    {ι : HermiteSobolev.Inclusion} {A : HermiteSobolev.L2Actions}
    (R : HermiteSobolev.TestActions ι A) (D : Set ℝ) [Countable D]
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D)) (r z : ℝ)
    (h : @MeasurePreserving _ _ (extendedSigma ν) (extendedSigma ν)
      (extendedTranslation R D r z) (extendedProbability ν) (extendedProbability ν)) :
    MeasurePreserving (extendedTranslation R D r z) ν ν := by
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  have hm := (continuous_extendedTranslation R D r z).measurable
  refine ⟨hm, ?_⟩
  -- Completion agrees with the original measure on every Borel set and preimage.
  ext s hs
  rw [Measure.map_apply hm hs, ← Measure.completion_apply ν (extendedTranslation R D r z ⁻¹' s),
    ← Measure.completion_apply ν s]
  have hsc : @MeasurableSet _ (extendedSigma ν) s := ⟨s, hs, Filter.EventuallyEq.rfl⟩
  have hsc' : @NullMeasurableSet _ (extendedSigma ν) s (extendedProbability ν) := by
    let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
    exact hsc.nullMeasurableSet
  exact @MeasurePreserving.measure_preimage _ _ (extendedSigma ν) (extendedSigma ν)
    _ _ _ h s hsc'

private theorem cesaro_lattice_generators_preserve
    {ι : HermiteSobolev.Inclusion} {A : HermiteSobolev.L2Actions}
    (R : HermiteSobolev.TestActions ι A) (D : Set ℝ) [Countable D]
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (h : ∀ r z : ℝ, @MeasurePreserving _ _ (extendedSigma ν) (extendedSigma ν)
      (extendedTranslation R D r z) (extendedProbability ν) (extendedProbability ν)) :
    AppendixB.generators_preserve ν (cesaro_lattice_action R D) := by
  -- Restrict the accepted completed invariance to Borel sets for each generator.
  intro i
  exact original_translation_preserves R D ν _ _ (h _ _)

private theorem cesaro_actual_generators_preserve
    (ι : HermiteSobolev.Inclusion) (A : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι A) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν) :
    AppendixB.generators_preserve ν (cesaro_lattice_action R D) := by
  obtain ⟨U, hr, hk, hU, S, hprob, hS, hw⟩ := hconstructed
  let : IsProbabilityMeasure ν := hprob
  -- The accepted actual translation invariance supplies every lattice generator.
  apply cesaro_lattice_generators_preserve R D ν
  intro r z
  exact extended_cesaro_limit_translation_measurePreserving ι A R P W hW hrecall
    Z hZ BM hBM D U hU hr hk ν S hS hw r z

private theorem memLp_original_of_completion
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ} {r : ℝ≥0∞}
    (hf : Measurable f)
    (h : @MemLp Ω ℝ (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω μ)))
      _ _ f r μ.completion) : MemLp f r μ := by
  -- Both pushforwards agree on the preimages of Borel sets.
  have hfc : @Measurable Ω ℝ
      (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω μ))) _ f :=
    fun s hs => (hf hs).nullMeasurableSet
  let μf := Measure.map f μ
  let μfc := @Measure.map Ω ℝ
    (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω μ))) _ f μ.completion
  have he : μfc = μf := by
    ext s hs
    exact (@Measure.map_apply Ω ℝ _ _ μ.completion f hfc s hs).trans
      (Measure.map_apply hf hs).symm
  have hm : MemLp id r μfc := by
    let : MeasurableSpace Ω := inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω μ))
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable hfc.aemeasurable).2 h
  rw [he] at hm
  exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable hf.aemeasurable).1 hm

private theorem continuous_cesaro_cocycle {D : Set ℝ} [Countable D] (lam : D) :
    Continuous (fun q : ExtendedSpace HermiteSobolev.HDual D ×
      AppendixB.Space 2 × AppendixB.Space 2 => cesaro_appendix_cocycle lam q.1 q.2.1 q.2.2) := by
  -- Evaluate the selected continuous cocycle jointly with its two endpoints.
  change Continuous (fun q : ExtendedSpace HermiteSobolev.HDual D ×
    AppendixB.Space 2 × AppendixB.Space 2 =>
      q.1.2 lam ((q.2.1 0, q.2.1 1), (q.2.2 0, q.2.2 1)))
  exact continuous_eval.comp (((continuous_apply lam).comp (continuous_snd.comp continuous_fst)).prodMk
    (by fun_prop))

private theorem cesaro_appendix_cell_moment {D : Set ℝ} [Countable D]
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D)) [IsProbabilityMeasure ν] (lam : D)
    (hunit : @MemLp _ ℝ (extendedSigma ν) _ _
      (fun p => cesaroUnitCellSup p lam) 4 (extendedProbability ν)) :
    AppendixB.cell_moment ν (cesaro_appendix_cocycle lam) 0 := by
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  let K := AppendixB.cell (0 : AppendixB.Lattice 2)
  have hK : K = Set.Icc 0 (1 : AppendixB.Space 2) := by
    ext x
    change ((fun i : Fin 2 => (((0 : AppendixB.Lattice 2) i : ℤ) : ℝ)) ≤ x ∧
      x ≤ (fun i : Fin 2 => (((0 : AppendixB.Lattice 2) i : ℤ) : ℝ)) +
        AppendixB.oneVector 2) ↔ _
    simp only [Pi.zero_apply, Int.cast_zero, ← Pi.zero_def, zero_add]
    rfl
  let : CompactSpace K := isCompact_iff_compactSpace.mp (hK ▸ isCompact_Icc)
  let readout (p : ExtendedSpace HermiteSobolev.HDual D) : C(K, ℝ) :=
    ⟨fun x => cesaro_appendix_cocycle lam p 0 x, by
      exact (continuous_cesaro_cocycle lam).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_subtype_val))⟩
  have hread : Measurable readout := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    exact ((continuous_cesaro_cocycle lam).comp
      (continuous_id.prodMk (continuous_const (y := (0, x.val))))).measurable
  -- The Appendix cell supremum is the finite compact-map norm.
  have heq (p : ExtendedSpace HermiteSobolev.HDual D) :
      AppendixB.cellSup (cesaro_appendix_cocycle lam) 0 p =
        ENNReal.ofReal ‖readout p‖ := by
    apply le_antisymm
    · exact iSup_le fun x => ENNReal.ofReal_le_ofReal (ContinuousMap.norm_coe_le_norm (readout p) x)
    · by_cases hf : AppendixB.cellSup (cesaro_appendix_cocycle lam) 0 p = ∞
      · rw [hf]
        exact le_top
      apply (ENNReal.ofReal_le_iff_le_toReal hf).2
      apply (ContinuousMap.norm_le _ ENNReal.toReal_nonneg).2
      intro x
      exact (ENNReal.ofReal_le_iff_le_toReal hf).1 (le_iSup_of_le x le_rfl)
  rw [AppendixB.cell_moment, funext heq]
  refine ⟨hread.norm.ennreal_ofReal, Eventually.of_forall fun _ => ENNReal.ofReal_lt_top, ?_⟩
  simp only [ENNReal.toReal_ofReal (norm_nonneg _)]
  -- Restrict the accepted cell moment to the nonnegative spatial half of the cell.
  have hm := memLp_original_of_completion (measurable_unit_cell_sup_borel lam) hunit
  apply (hm.mono_exponent (show (2 : ℝ≥0∞) ≤ 4 by norm_num)).mono hread.norm.aestronglyMeasurable
  apply Eventually.of_forall
  intro p
  rw [Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (show 0 ≤ cesaroUnitCellSup p lam from norm_nonneg _)]
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
  intro x
  have hx : (x : AppendixB.Space 2) ∈ Set.Icc 0 (1 : AppendixB.Space 2) := hK ▸ x.2
  exact cesaro_unit_cell_abs_le_sup p lam _ _ (hx.1 0) (hx.2 0)
    (abs_le.mpr ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (hx.1 1), hx.2 1⟩)

private noncomputable def cesaro_box_norm : AppendixB.SpatialNorm 2 :=
  ⟨normSeminorm ℝ _, fun _ h => norm_eq_zero.mp h⟩

private theorem cesaro_box_norm_le (x : AppendixB.Space 2) {R : ℝ} (hR : 0 ≤ R) :
    cesaro_box_norm.val x ≤ R ↔ |x 0| ≤ R ∧ |x 1| ≤ R := by
  -- The product norm is the maximum of the two absolute coordinates.
  change ‖x‖ ≤ R ↔ _
  rw [pi_norm_le_iff_of_nonneg hR, Fin.forall_fin_two]
  rfl

private theorem cesaro_appendix_axis_limit {D : Set ℝ} (lam : D)
    (p : ExtendedSpace HermiteSobolev.HDual D) (m : AppendixB.Space 2)
    (h : Tendsto (fun n : ℕ => (n : ℝ≥0∞)⁻¹ *
      AppendixB.shapeErrorSup cesaro_box_norm (cesaro_appendix_cocycle lam)
        m p (1 * (n : ℝ≥0))) atTop (𝓝 0)) (i : Fin 2) :
    Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹) *
      cesaro_appendix_cocycle lam p 0 (fun j => if j = i then (n + 1 : ℕ) else 0))
      atTop (𝓝 (m i)) := by
  -- The positive integer axis lies in the radius-one expanding box.
  have hsucc : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N => ⟨N, fun n hn => hn.trans (Nat.le_succ n)⟩
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hsmall := (ENNReal.tendsto_nhds_zero.mp (h.comp hsucc))
    (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
  refine ⟨N, fun n hn => ?_⟩
  let r : ℝ := ((n + 1 : ℕ) : ℝ)
  let a : AppendixB.Space 2 := fun j => if j = i then r else 0
  have hr : 0 < r := by dsimp [r]; positivity
  have ha : ‖a‖ ≤ r := by
    apply (pi_norm_le_iff_of_nonneg hr.le).2
    intro j
    by_cases hj : j = i <;> simp [a, hj, abs_of_pos hr, hr.le]
  have hbox : max (cesaro_box_norm.val 0) (cesaro_box_norm.val a) ≤
      ((1 * ((n + 1 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) := by
    change max ‖(0 : AppendixB.Space 2)‖ ‖a‖ ≤ _
    simpa only [one_mul, NNReal.coe_natCast, norm_zero, max_eq_right (norm_nonneg _)] using ha
  have hdrift : (∑ j, m j * (a j - (0 : AppendixB.Space 2) j)) = m i * r := by
    simp [a, Finset.sum_ite_eq']
  have hpoint : ENNReal.ofReal |cesaro_appendix_cocycle lam p 0 a - m i * r| ≤
      AppendixB.shapeErrorSup cesaro_box_norm (cesaro_appendix_cocycle lam) m p
        (1 * ((n + 1 : ℕ) : ℝ≥0)) := by
    rw [← hdrift]
    exact le_iSup_of_le ⟨(0, a), hbox⟩ le_rfl
  have hinv : ENNReal.ofReal r⁻¹ = ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hr]
    exact congrArg Inv.inv (ENNReal.ofReal_natCast (n + 1))
  -- Normalize the single-axis error and use the Appendix limit.
  change dist (r⁻¹ * cesaro_appendix_cocycle lam p 0 a) (m i) < ε
  have he : r⁻¹ * cesaro_appendix_cocycle lam p 0 a - m i =
      r⁻¹ * (cesaro_appendix_cocycle lam p 0 a - m i * r) := by
    field_simp
  rw [Real.dist_eq, he, abs_mul, abs_of_pos (inv_pos.mpr hr)]
  have hb : ENNReal.ofReal (r⁻¹ * |cesaro_appendix_cocycle lam p 0 a - m i * r|) ≤
      ENNReal.ofReal (ε / 2) := by
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hr.le), hinv]
    exact (mul_le_mul_right hpoint _).trans (hN n hn)
  have hreal := (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ ε / 2 by positivity)).1 hb
  linarith only [hreal, hε]

private theorem cesaro_appendix_box_error {D : Set ℝ} (lam : D)
    (p : ExtendedSpace HermiteSobolev.HDual D) (m : AppendixB.Space 2)
    (ht : m 0 = -1 / 24 + (lam : ℝ) ^ 2 / 2) (hx : m 1 = (lam : ℝ))
    (C : ℝ≥0) (n : ℕ+) :
    cocycleExpandingBoxError (p.2 lam) lam C n = ((n : ℕ) : ℝ≥0∞)⁻¹ *
      AppendixB.shapeErrorSup cesaro_box_norm (cesaro_appendix_cocycle lam) m p
        (C * ((n : ℕ) : ℝ≥0)) := by
  -- Identify the index sets and the centered integrands in both suprema.
  have hmem (a b : AppendixB.Space 2) :
      max (cesaro_box_norm.val a) (cesaro_box_norm.val b) ≤
        ((C * ((n : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) ↔
      ((a 0, a 1), (b 0, b 1)) ∈ cocycleExpandingBox C n := by
    rw [max_le_iff, cesaro_box_norm_le _ (by positivity), cesaro_box_norm_le _ (by positivity)]
    simp only [NNReal.coe_mul, NNReal.coe_natCast, cocycleExpandingBox, Set.mem_ofPred_eq]
    tauto
  have herr (a b : AppendixB.Space 2) :
      cocycleShapeError (p.2 lam) lam ((a 0, a 1), (b 0, b 1)) =
        cesaro_appendix_cocycle lam p a b - ∑ i, m i * (b i - a i) := by
    simp only [cocycleShapeError, cesaro_appendix_cocycle, extendedBusemann,
      cocycleTimeSlope, Fin.sum_univ_two, ht, hx]
    ring
  unfold cocycleExpandingBoxError
  rw [show ENNReal.ofReal ((n : ℝ)⁻¹) = ((n : ℕ) : ℝ≥0∞)⁻¹ by
    rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast n.pos)]
    exact congrArg Inv.inv (ENNReal.ofReal_natCast (n : ℕ))]
  congr 1
  apply le_antisymm
  · apply iSup_le
    intro q
    let a : AppendixB.Space 2 := ![q.val.1.1, q.val.1.2]
    let b : AppendixB.Space 2 := ![q.val.2.1, q.val.2.2]
    have he : ((a 0, a 1), (b 0, b 1)) = q.val := rfl
    rw [← he, herr]
    exact le_iSup_of_le ⟨(a, b), (hmem a b).2 (he.symm ▸ q.2)⟩ le_rfl
  · apply iSup_le
    intro q
    rw [← herr]
    exact le_iSup_of_le ⟨_, (hmem q.val.1 q.val.2).1 q.2⟩ le_rfl

/-- The actual dense CDRP cocycles have the continuous expanding-box shape
by `AppendixB.cocycle_shape_provider` (KE40, `lm:Bus54`). -/
theorem cesaro_dense_cocycle_box_shape_ae
    (ι : HermiteSobolev.Inclusion) (A : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι A) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν) :
    letI : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
    ∀ᵐ p ∂extendedProbability ν, ∀ (lam : D) (C : ℝ), 0 < C →
      Tendsto (cocycleExpandingBoxError (p.2 lam) lam C) atTop (𝓝 0) := by
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  obtain ⟨U, hr, hk, hU, S, hprob, hS, hw⟩ := hconstructed
  let : IsProbabilityMeasure ν := hprob
  have hconstructed : is_cesaro_limit_law P BM D Z ν :=
    ⟨U, hr, hk, hU, S, hprob, hS, hw⟩
  have hc := cesaro_limit_cocycle_ae ι P BM D U hr hk ν S hS hw
  have hT := cesaro_actual_generators_preserve ι A R P W hW hrecall Z hZ BM hBM D ν hconstructed
  have ht := cesaro_positive_temporal_slope_ae ι A R P W hW hrecall Z hZ BM hBM D ν hconstructed
  have hs := cesaro_dense_spatial_shape_ae ι P W hW Z hZ BM hBM D ν hconstructed
  -- Invoke Appendix B separately at each dense slope on the Borel probability space.
  have hshape (lam : D) : ∃ m : ExtendedSpace HermiteSobolev.HDual D → AppendixB.Space 2,
      ∀ᵐ p ∂ν, ∀ C : ℝ≥0, 0 < C →
        Tendsto (fun n : ℕ => (n : ℝ≥0∞)⁻¹ *
          AppendixB.shapeErrorSup cesaro_box_norm (cesaro_appendix_cocycle lam)
            (m p) p (C * (n : ℝ≥0))) atTop (𝓝 0) := by
    have hF : AppendixB.is_cocycle ν (cesaro_appendix_cocycle lam) := by
      have ha : ∀ᵐ p ∂ν, ∀ x y z,
          cesaro_appendix_cocycle lam p x y + cesaro_appendix_cocycle lam p y z =
            cesaro_appendix_cocycle lam p x z :=
        hc.mono fun p hp x y z => (hp lam).1 (x 0, x 1) (y 0, y 1) (z 0, z 1)
      obtain ⟨E, hE, hEm, hEa⟩ := ha.exists_measurable_mem
      exact ⟨(continuous_cesaro_cocycle lam).measurable, E, hEm,
        (mem_ae_iff_prob_eq_one hEm).1 hE, hEa⟩
    have hp : (↑(2 : ℕ) : ℝ) < 4 := by norm_num
    have hEdge : ∀ i, MemLp (AppendixB.edge (cesaro_appendix_cocycle lam) i)
        (ENNReal.ofReal 4) ν := by
      intro i
      rw [ENNReal.ofReal_ofNat]
      apply memLp_original_of_completion (f := AppendixB.edge (cesaro_appendix_cocycle lam) i)
        (((continuous_cesaro_cocycle lam).comp
          (continuous_id.prodMk (continuous_const (y := (0, AppendixB.basisVector i))))).measurable)
      -- Use the actual temporal fourth moment and the centered Brownian spatial law.
      fin_cases i
      · have h := cesaro_dense_temporal_edge_memLp_four ι P W hW Z hZ BM hBM D ν hconstructed lam
        change @MemLp _ ℝ (extendedSigma ν) _ _
          (AppendixB.edge (cesaro_appendix_cocycle lam) 0) 4 (extendedProbability ν)
        exact h
      · have hb := cesaro_dense_centered_spatial_brownian ι P W hW Z hZ BM hBM D ν hconstructed 0 lam
        have hl := hb.1.hasLaw_eval 1
        have hcenter := hl.memLp (memLp_id_gaussianReal 4)
        let : IsProbabilityMeasure (extendedProbability ν) := ⟨hprob.measure_univ⟩
        have h := hcenter.add (memLp_const (lam : ℝ))
        have he :
            (fun ω : ExtendedSpace HermiteSobolev.HDual D =>
              extendedBusemann ω lam ((0, 0), (0, 1)) - (lam : ℝ)) +
              (fun _ => (lam : ℝ)) =
            (fun ω => extendedBusemann ω lam ((0, 0), (0, 1))) := by
          funext ω
          exact sub_add_cancel _ _
        simp only [ContinuousMap.coe_mk, NNReal.coe_one, mul_one] at h
        rw [he] at h
        change @MemLp _ ℝ (extendedSigma ν) _ _
          (AppendixB.edge (cesaro_appendix_cocycle lam) 1) 4 (extendedProbability ν)
        exact h
    have hCell := cesaro_appendix_cell_moment ν lam
      (cesaro_dense_unit_cell_memLp_four ι P W hW Z hZ BM hBM D ν hconstructed lam)
    -- The path factor is a countable product of complete separable compact-open spaces.
    let : PolishSpace (ExtendedSpace HermiteSobolev.HDual D) :=
      { toSecondCountableTopology := inferInstanceAs
          (SecondCountableTopology (HermiteSobolev.HDual × (D → ContinuousCocycle)))
        toIsCompletelyMetrizableSpace := inferInstanceAs
          (TopologicalSpace.IsCompletelyMetrizableSpace
            (HermiteSobolev.HDual × (D → ContinuousCocycle))) }
    obtain ⟨E, hEm, hE, hlim⟩ := AppendixB.cocycle_shape_provider (by decide) ν
      (cesaro_lattice_action R D) hT cesaro_box_norm _ hF
      (cesaro_lattice_covariant R D ν lam) 4 hp 0 hEdge hCell
    have hEa : ∀ᵐ p ∂ν, p ∈ E := (mem_ae_iff_prob_eq_one hEm).2 hE
    exact ⟨_, hEa.mono hlim⟩
  -- Completion preserves the conull Appendix event. Intersect over the countable slopes.
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  apply ae_all_iff.mpr
  intro lam
  obtain ⟨m, hm⟩ := hshape lam
  filter_upwards [ht, hs, (show ∀ᵐ p ∂extendedProbability ν, _ from hm)] with p hpt hps hp
  -- Compare the two limits along each positive integer axis.
  have htime : m p 0 = -1 / 24 + (lam : ℝ) ^ 2 / 2 := by
    apply tendsto_nhds_unique _ (hpt lam)
    simpa [cesaro_appendix_cocycle, Nat.cast_succ] using
      cesaro_appendix_axis_limit lam p (m p) (hp 1 one_pos) 0
  have hspace : m p 1 = (lam : ℝ) := by
    have hknown : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹) *
        extendedBusemann p lam ((0, 0), (0, (n + 1 : ℕ)))) atTop (𝓝 (lam : ℝ)) := by
      apply Metric.tendsto_atTop.mpr
      intro ε hε
      obtain ⟨N, hN⟩ := hps lam 1 ε hε
      refine ⟨N, fun n hn => ?_⟩
      have he := hN (Nat.succPNat n) (hn.trans (Nat.le_succ n)) 0
        (by simp; positivity) ((n + 1 : ℕ) : ℝ) (by rw [abs_of_nonneg (by positivity)]; simp)
      let r : ℝ := ((n + 1 : ℕ) : ℝ)
      have hr : 0 < r := by dsimp [r]; positivity
      rw [Real.dist_eq, show r⁻¹ * extendedBusemann p lam ((0, 0), (0, r)) - (lam : ℝ) =
          r⁻¹ * (extendedBusemann p lam ((0, 0), (0, r)) - (lam : ℝ) * r) by field_simp,
        abs_mul, abs_of_pos (inv_pos.mpr hr)]
      apply (inv_mul_lt_iff₀ hr).2
      rw [mul_comm r ε]
      simpa only [Int.cast_zero, Nat.succPNat_coe] using he
    apply tendsto_nhds_unique _ hknown
    simpa [cesaro_appendix_cocycle] using
      cesaro_appendix_axis_limit lam p (m p) (hp 1 one_pos) 1
  intro C hC
  let Cnn : ℝ≥0 := ⟨C, hC.le⟩
  -- Restrict from natural radii to positive naturals and use the exact box error.
  change Tendsto (fun n : ℕ+ => cocycleExpandingBoxError (p.2 lam) lam (Cnn : ℝ) n) atTop (𝓝 0)
  simp_rw [cesaro_appendix_box_error lam p (m p) htime hspace Cnn]
  exact
    (hp Cnn hC).comp tendsto_PNat_val_atTop_atTop

end KPZErgodicity

end
