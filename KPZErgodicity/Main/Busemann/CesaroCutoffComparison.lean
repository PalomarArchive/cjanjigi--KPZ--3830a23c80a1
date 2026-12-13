module

public import KPZErgodicity.Main.Busemann.BrownianRestart
public import KPZErgodicity.Main.Busemann.CesaroBaseMarginal
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import HermiteSobolev.Frozen.Space.InstBorelSpaceHDual
public import HermiteSobolev.Space.DualBorel
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction

/-- The restriction in `finiteStartLawRestriction` is measurable. -/
theorem measurable_finiteStartLawRestriction {Ω : Type*} [MeasurableSpace Ω]
    (D : Set ℝ) (T R : ℝ) (hTR : T ≤ R) :
    Measurable (finiteStartLawRestriction (Ω := Ω) D T R hTR) := by
  -- Restricting a path is precomposition by the continuous inclusion of future points.
  let i : C((Set.Ici R × ℝ) × (Set.Ici R × ℝ),
      (Set.Ici T × ℝ) × (Set.Ici T × ℝ)) :=
    ⟨fun p => ((⟨p.1.1.1, hTR.trans p.1.1.2⟩, p.1.2),
      (⟨p.2.1.1, hTR.trans p.2.1.2⟩, p.2.2)), by fun_prop⟩
  have hcont : Continuous (finiteStartFutureRestriction T R hTR) := by
    change Continuous (fun b : FiniteStartIncrementPath T => b.comp i)
    exact ContinuousMap.continuous_precomp i
  -- The product and slope coordinates are measurable separately.
  exact measurable_fst.prodMk (Measurable.of_eval fun lam =>
    hcont.measurable.comp ((measurable_pi_apply lam).comp measurable_snd))

/-- The readout in `finiteStartLawReadout` commutes with future restriction. -/
theorem finiteStartLawReadout_restriction {Ω : Type*} (D : Set ℝ) (T R : ℝ)
    (hTR : T ≤ R) (U : BrownianStartFamily Ω) (S : Set.Iic T) :
    finiteStartLawRestriction D T R hTR ∘ finiteStartLawReadout D T U S =
      finiteStartLawReadout D R U ⟨S.1, S.2.trans hTR⟩ := by
  -- Both log differences use the original start, with only the domain restricted.
  funext p
  apply Prod.ext rfl
  funext lam
  ext q
  rfl

/-- The same-start law in `finiteStartLaw` restricts to the later cutoff. -/
theorem finiteStartLaw_map_restriction {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (BM : Measure C(ℝ, ℝ)) (D : Set ℝ) (T R : ℝ)
    (hTR : T ≤ R) (U : BrownianStartFamily Ω) (S : Set.Iic T)
    (hT : AEMeasurable (finiteStartLawReadout D T U S) (P.prod BM))
    (hR : AEMeasurable (finiteStartLawReadout D R U ⟨S.1, S.2.trans hTR⟩)
      (P.prod BM)) :
    (finiteStartLaw P BM D T U S hT).map (finiteStartLawRestriction D T R hTR) =
      finiteStartLaw P BM D R U ⟨S.1, S.2.trans hTR⟩ hR := by
  -- Replace the chosen measurable representatives by the original readouts.
  rw [finiteStartLaw, Measure.mapₗ_mk_apply_of_aemeasurable hT,
    finiteStartLaw, Measure.mapₗ_mk_apply_of_aemeasurable hR]
  -- Compose the two maps and identify the deterministic readouts.
  rw [AEMeasurable.map_map_of_aemeasurable
    (measurable_finiteStartLawRestriction D T R hTR).aemeasurable hT,
    finiteStartLawReadout_restriction]

/-- The averaging time measure in `finiteStartCesaroLaw` embeds into the later window. -/
theorem finiteStartCesaroLaw_time_map (S T R : ℝ) (hTR : T ≤ R) :
    ((Measure.comap Subtype.val (volume : Measure ℝ) : Measure (Set.Iic T)).restrict
      {u | S ≤ u.1}).map (fun u : Set.Iic T => (⟨u.1, u.2.trans hTR⟩ : Set.Iic R)) =
    (Measure.comap Subtype.val (volume : Measure ℝ) : Measure (Set.Iic R)).restrict
      {u | S ≤ u.1 ∧ u.1 ≤ T} := by
  -- Compare the images of measurable sets under the two subtype projections.
  let i : Set.Iic T → Set.Iic R := fun u => ⟨u.1, u.2.trans hTR⟩
  have hi : Measurable i := measurable_subtype_coe.subtype_mk
  ext A hA
  have hleft : MeasurableSet (i ⁻¹' A ∩ {u : Set.Iic T | S ≤ u.1}) :=
    (hi hA).inter (measurableSet_Ici.preimage measurable_subtype_coe)
  have hright : MeasurableSet (A ∩ {u : Set.Iic R | S ≤ u.1 ∧ u.1 ≤ T}) :=
    hA.inter ((measurableSet_Ici.preimage measurable_subtype_coe).inter
      (measurableSet_Iic.preimage measurable_subtype_coe))
  rw [Measure.map_apply hi hA, Measure.restrict_apply (hi hA),
    Measure.restrict_apply hA,
    Measure.comap_apply _ Subtype.val_injective
      (fun _ hs => measurableSet_Iic.subtype_image hs) _ hleft,
    Measure.comap_apply _ Subtype.val_injective
      (fun _ hs => measurableSet_Iic.subtype_image hs) _ hright]
  congr 1
  ext x
  constructor
  · rintro ⟨u, ⟨huA, huS⟩, rfl⟩
    exact ⟨i u, ⟨huA, huS, u.2⟩, rfl⟩
  · rintro ⟨u, ⟨huA, huS, huT⟩, rfl⟩
    exact ⟨⟨u.1, huT⟩, ⟨huA, huS⟩, rfl⟩

/-- The time measure in `finiteStartCesaroLaw` splits at an intermediate cutoff. -/
theorem finiteStartCesaroLaw_time_split (S T R : ℝ) (hST : S ≤ T) :
    (Measure.comap Subtype.val (volume : Measure ℝ) : Measure (Set.Iic R)).restrict
        {u | S ≤ u.1} =
      (Measure.comap Subtype.val (volume : Measure ℝ) : Measure (Set.Iic R)).restrict
        {u | S ≤ u.1 ∧ u.1 ≤ T} +
      (Measure.comap Subtype.val (volume : Measure ℝ) : Measure (Set.Iic R)).restrict
        {u | T ≤ u.1} := by
  let μ : Measure (Set.Iic R) := Measure.comap Subtype.val (volume : Measure ℝ)
  let A : Set (Set.Iic R) := {u | S ≤ u.1 ∧ u.1 ≤ T}
  let B : Set (Set.Iic R) := {u | T ≤ u.1}
  -- The two closed intervals overlap only at a volume-null point.
  have hnull : μ {u | u.1 = T} = 0 := by
    have hm : MeasurableSet {u : Set.Iic R | u.1 = T} :=
      (measurableSet_singleton T).preimage measurable_subtype_coe
    rw [show μ = Measure.comap Subtype.val (volume : Measure ℝ) from rfl,
      Measure.comap_apply _ Subtype.val_injective
        (fun _ hs => measurableSet_Iic.subtype_image hs) _ hm]
    apply measure_mono_null _ (show (volume : Measure ℝ) {T} = 0 from measure_singleton T)
    rintro x ⟨u, hu, rfl⟩
    exact hu
  have hd : AEDisjoint μ A B := by
    apply measure_mono_null (show A ∩ B ⊆ {u | u.1 = T} from ?_) hnull
    intro u hu
    exact le_antisymm hu.1.2 hu.2
  have hu : A ∪ B = {u : Set.Iic R | S ≤ u.1} := by
    ext u
    simp only [Set.mem_union, Set.mem_ofPred_eq, A, B]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact hST.trans h
    · intro h
      rcases le_total u.1 T with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr h'
  -- Add the restrictions, using the null overlap.
  have hB : MeasurableSet B := measurableSet_Ici.preimage measurable_subtype_coe
  simpa only [hu, A, B, μ] using Measure.restrict_union₀ hd hB.nullMeasurableSet

/-- The unnormalized `finiteStartCesaroLaw` kernel measures split at the cutoff. -/
theorem finiteStartCesaroLaw_bind_split {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (BM : Measure C(ℝ, ℝ)) (D : Set ℝ)
    (S T R : ℝ) (hST : S ≤ T) (hTR : T ≤ R) (U : BrownianStartFamily Ω)
    (hT : ∀ u : Set.Iic T, AEMeasurable (finiteStartLawReadout D T U u) (P.prod BM))
    (hR : ∀ u : Set.Iic R, AEMeasurable (finiteStartLawReadout D R U u) (P.prod BM))
    (kT : Measurable (fun u => finiteStartLaw P BM D T U u (hT u)))
    (kR : Measurable (fun u => finiteStartLaw P BM D R U u (hR u))) :
    (((Measure.comap Subtype.val (volume : Measure ℝ) : Measure (Set.Iic R)).restrict
        {u | S ≤ u.1}).bind (finiteStartLawKernel P BM D R U hR kR)) =
      (((Measure.comap Subtype.val (volume : Measure ℝ) : Measure (Set.Iic T)).restrict
        {u | S ≤ u.1}).bind (finiteStartLawKernel P BM D T U hT kT)).map
          (finiteStartLawRestriction D T R hTR) +
      (((Measure.comap Subtype.val (volume : Measure ℝ) : Measure (Set.Iic R)).restrict
        {u | T ≤ u.1}).bind (finiteStartLawKernel P BM D R U hR kR)) := by
  let i : Set.Iic T → Set.Iic R := fun u => ⟨u.1, u.2.trans hTR⟩
  have hi : Measurable i := measurable_subtype_coe.subtype_mk
  have hr := measurable_finiteStartLawRestriction (Ω := Ω) D T R hTR
  -- Split the time measure and integrate the later-window kernel on each part.
  ext A hA
  rw [Measure.bind_apply hA (finiteStartLawKernel P BM D R U hR kR).aemeasurable,
    finiteStartCesaroLaw_time_split S T R hST, lintegral_add_measure,
    Measure.add_apply, Measure.map_apply hr hA,
    Measure.bind_apply (hr hA) (finiteStartLawKernel P BM D T U hT kT).aemeasurable,
    Measure.bind_apply hA (finiteStartLawKernel P BM D R U hR kR).aemeasurable]
  congr 1
  -- The first time measure is the embedded earlier time measure.
  rw [← finiteStartCesaroLaw_time_map S T R hTR,
    lintegral_map ((finiteStartLawKernel P BM D R U hR kR).measurable_coe hA) hi]
  apply lintegral_congr
  intro u
  change finiteStartLaw P BM D R U (i u) (hR (i u)) A =
    finiteStartLaw P BM D T U u (hT u) (finiteStartLawRestriction D T R hTR ⁻¹' A)
  rw [← Measure.map_apply hr hA, finiteStartLaw_map_restriction]

/-- The normalized laws `finiteStartCesaroLaw` satisfy the exact cutoff mixture. -/
theorem finiteStartCesaroLaw_cutoff_combination {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (BM : Measure C(ℝ, ℝ)) (D : Set ℝ)
    (S T R : ℝ) (hST : S < T) (hTR : T < R) (U : BrownianStartFamily Ω)
    (hT : ∀ u : Set.Iic T, AEMeasurable (finiteStartLawReadout D T U u) (P.prod BM))
    (hR : ∀ u : Set.Iic R, AEMeasurable (finiteStartLawReadout D R U u) (P.prod BM))
    (kT : Measurable (fun u => finiteStartLaw P BM D T U u (hT u)))
    (kR : Measurable (fun u => finiteStartLaw P BM D R U u (hR u))) :
    finiteStartCesaroLaw P BM D R U hR kR ⟨S, hST.trans hTR⟩ =
      (ENNReal.ofReal (T - S) / ENNReal.ofReal (R - S)) •
        (finiteStartCesaroLaw P BM D T U hT kT ⟨S, hST⟩).map
          (finiteStartLawRestriction D T R hTR.le) +
      (ENNReal.ofReal (R - T) / ENNReal.ofReal (R - S)) •
        finiteStartCesaroLaw P BM D R U hR kR ⟨T, hTR⟩ := by
  -- Both shorter intervals have positive finite lengths, so their factors cancel.
  have hcancel (a b : ℝ) (hab : 0 < a) :
      (ENNReal.ofReal a / ENNReal.ofReal b) * (ENNReal.ofReal a)⁻¹ =
        (ENNReal.ofReal b)⁻¹ := by
    rw [div_eq_mul_inv, mul_comm (ENNReal.ofReal a), mul_assoc,
      ENNReal.mul_inv_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hab)) ENNReal.ofReal_ne_top,
      mul_one]
  -- Apply the unnormalized split and distribute the common normalization.
  rw [finiteStartCesaroLaw, finiteStartCesaroLaw, finiteStartCesaroLaw,
    Measure.map_smul _ (measurable_finiteStartLawRestriction D T R hTR.le).aemeasurable,
    smul_smul, smul_smul, hcancel _ _ (sub_pos.mpr hST),
    hcancel _ _ (sub_pos.mpr hTR), ← smul_add,
    ← finiteStartCesaroLaw_bind_split P BM D S T R hST.le hTR.le U hT hR kT kR]

/-- The cutoff mixture for `finiteStartCesaroLaw` gives the bounded-test estimate,
provided open sets of the window are measurable. -/
private theorem finiteStartCesaroLaw_cutoff_test_aux {Ω : Type*} [MeasurableSpace Ω]
    [TopologicalSpace Ω]
    (P : Measure Ω) (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure P]
    [IsProbabilityMeasure BM] (D : Set ℝ) (S T R : ℝ) (hST : S < T) (hTR : T < R)
    [OpensMeasurableSpace (FiniteStartLawSpace Ω D R)] (U : BrownianStartFamily Ω)
    (hT : ∀ u : Set.Iic T, AEMeasurable (finiteStartLawReadout D T U u) (P.prod BM))
    (hR : ∀ u : Set.Iic R, AEMeasurable (finiteStartLawReadout D R U u) (P.prod BM))
    (kT : Measurable (fun u => finiteStartLaw P BM D T U u (hT u)))
    (kR : Measurable (fun u => finiteStartLaw P BM D R U u (hR u)))
    (f : FiniteStartLawSpace Ω D R →ᵇ ℝ) :
    Integrable f (finiteStartCesaroLaw P BM D R U hR kR ⟨S, hST.trans hTR⟩) ∧
    Integrable f ((finiteStartCesaroLaw P BM D T U hT kT ⟨S, hST⟩).map
      (finiteStartLawRestriction D T R hTR.le)) ∧
    |(∫ x, f x ∂(finiteStartCesaroLaw P BM D R U hR kR ⟨S, hST.trans hTR⟩)) -
      ∫ x, f x ∂((finiteStartCesaroLaw P BM D T U hT kT ⟨S, hST⟩).map
        (finiteStartLawRestriction D T R hTR.le))| ≤ 2 * ‖f‖ * (R - T) / (R - S) := by
  let μ := (finiteStartCesaroLaw P BM D T U hT kT ⟨S, hST⟩).map
    (finiteStartLawRestriction D T R hTR.le)
  let ν := finiteStartCesaroLaw P BM D R U hR kR ⟨T, hTR⟩
  let ρ := finiteStartCesaroLaw P BM D R U hR kR ⟨S, hST.trans hTR⟩
  let a := ENNReal.ofReal (T - S) / ENNReal.ofReal (R - S)
  let b := ENNReal.ofReal (R - T) / ENNReal.ofReal (R - S)
  -- All three measures are probability measures, including the pushforward.
  let : IsProbabilityMeasure (finiteStartCesaroLaw P BM D T U hT kT ⟨S, hST⟩) :=
    finiteStartCesaroLaw_isProbabilityMeasure P BM D T U hT kT _
  let : IsProbabilityMeasure μ := inferInstance
  let : IsProbabilityMeasure ν := finiteStartCesaroLaw_isProbabilityMeasure P BM D R U hR kR _
  let : IsProbabilityMeasure ρ := finiteStartCesaroLaw_isProbabilityMeasure P BM D R U hR kR _
  have hfμ : Integrable f μ := f.integrable μ
  have hfν : Integrable f ν := f.integrable ν
  refine ⟨f.integrable ρ, hfμ, ?_⟩
  have ha : a ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofReal_ne_top
    (ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hST.trans hTR))))
  have hb : b ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofReal_ne_top
    (ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hST.trans hTR))))
  have hm : ρ = a • μ + b • ν :=
    finiteStartCesaroLaw_cutoff_combination P BM D S T R hST hTR U hT hR kT kR
  have hA : a.toReal = (T - S) / (R - S) := by
    simp [a, ENNReal.toReal_div, (sub_nonneg.mpr hST.le),
      (sub_nonneg.mpr (hST.trans hTR).le)]
  have hB : b.toReal = (R - T) / (R - S) := by
    simp [b, ENNReal.toReal_div, (sub_nonneg.mpr hTR.le),
      (sub_nonneg.mpr (hST.trans hTR).le)]
  have hsum : a.toReal + b.toReal = 1 := by
    rw [hA, hB, ← add_div]
    have hn : T - S + (R - T) = R - S := by ring
    rw [hn, div_self (ne_of_gt (sub_pos.mpr (hST.trans hTR)))]
  -- Integrate the mixture and bound each probability mean by the sup norm.
  have hμ : |∫ x, f x ∂μ| ≤ ‖f‖ := by simpa only [Real.norm_eq_abs] using f.norm_integral_le_norm μ
  have hν : |∫ x, f x ∂ν| ≤ ‖f‖ := by simpa only [Real.norm_eq_abs] using f.norm_integral_le_norm ν
  have hmix : (∫ x, f x ∂ρ) = a.toReal * (∫ x, f x ∂μ) +
      b.toReal * (∫ x, f x ∂ν) := by
    rw [hm, integral_add_measure (hfμ.smul_measure ha) (hfν.smul_measure hb),
      integral_smul_measure, integral_smul_measure]
    rfl
  change |(∫ x, f x ∂ρ) - ∫ x, f x ∂μ| ≤ _
  rw [hmix]
  have heq : a.toReal * (∫ x, f x ∂μ) + b.toReal * (∫ x, f x ∂ν) -
      (∫ x, f x ∂μ) = b.toReal * ((∫ x, f x ∂ν) - ∫ x, f x ∂μ) := by
    have haeq : a.toReal = 1 - b.toReal := by linarith only [hsum]
    rw [haeq]
    ring
  rw [heq, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, hB]
  have hdiff : |(∫ x, f x ∂ν) - ∫ x, f x ∂μ| ≤ 2 * ‖f‖ := by
    calc
      _ ≤ |∫ x, f x ∂ν| + |∫ x, f x ∂μ| := abs_sub _ _
      _ ≤ 2 * ‖f‖ := by linarith only [hμ, hν]
  have hnonneg : 0 ≤ (R - T) / (R - S) :=
    div_nonneg (sub_nonneg.mpr hTR.le) (sub_nonneg.mpr (hST.trans hTR).le)
  calc
    _ ≤ ((R - T) / (R - S)) * (2 * ‖f‖) := mul_le_mul_of_nonneg_left hdiff hnonneg
    _ = 2 * ‖f‖ * (R - T) / (R - S) := by ring

/-- The cutoff mixture of `finiteStartCesaroLaw` bounds every bounded continuous
test on the canonical countable-slope window. -/
theorem finiteStartCesaroLaw_cutoff_test
    (P : Measure HermiteSobolev.HDual) (BM : Measure C(ℝ, ℝ))
    [IsProbabilityMeasure P] [IsProbabilityMeasure BM] (D : Set ℝ) [Countable D]
    (S T R : ℝ) (hST : S < T) (hTR : T < R)
    (U : BrownianStartFamily HermiteSobolev.HDual)
    (hT : ∀ u : Set.Iic T, AEMeasurable (finiteStartLawReadout D T U u) (P.prod BM))
    (hR : ∀ u : Set.Iic R, AEMeasurable (finiteStartLawReadout D R U u) (P.prod BM))
    (kT : Measurable (fun u => finiteStartLaw P BM D T U u (hT u)))
    (kR : Measurable (fun u => finiteStartLaw P BM D R U u (hR u)))
    (f : FiniteStartLawSpace HermiteSobolev.HDual D R →ᵇ ℝ) :
    Integrable f (finiteStartCesaroLaw P BM D R U hR kR ⟨S, hST.trans hTR⟩) ∧
    Integrable f ((finiteStartCesaroLaw P BM D T U hT kT ⟨S, hST⟩).map
      (finiteStartLawRestriction D T R hTR.le)) ∧
    |(∫ x, f x ∂(finiteStartCesaroLaw P BM D R U hR kR ⟨S, hST.trans hTR⟩)) -
      ∫ x, f x ∂((finiteStartCesaroLaw P BM D T U hT kT ⟨S, hST⟩).map
        (finiteStartLawRestriction D T R hTR.le))| ≤ 2 * ‖f‖ * (R - T) / (R - S) := by
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.HDual.polishSpace
  let : LocallyCompactSpace (Set.Ici R) := isClosed_Ici.locallyCompactSpace
  exact finiteStartCesaroLaw_cutoff_test_aux P BM D S T R hST hTR U hT hR kT kR f

end KPZErgodicity

end
