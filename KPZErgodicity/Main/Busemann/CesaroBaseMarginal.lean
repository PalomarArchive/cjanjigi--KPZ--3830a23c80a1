module

public import KPZErgodicity.Frozen.Main.CesaroLaw.FiniteStartCesaroLaw
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-! The fixed noise marginal of the finite-window laws in `lm:tight`. -/

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]
  (P : Measure Ω) (BM : Measure C(ℝ, ℝ))
  [IsProbabilityMeasure P] [IsProbabilityMeasure BM]
  (D : Set ℝ) (T : ℝ) (U : BrownianStartFamily Ω)

omit [IsProbabilityMeasure P] in
/-- The finite-start joint law has noise marginal `P`, as used in `lm:tight`. -/
theorem finiteStartLaw_map_fst (S : Set.Iic T)
    (hreadout : AEMeasurable (finiteStartLawReadout D T U S) (P.prod BM)) :
    (finiteStartLaw P BM D T U S hreadout).map
      (Prod.fst : FiniteStartLawSpace Ω D T → Ω) = P := by
  -- Use the measurable representative selected in the frozen definition.
  rw [finiteStartLaw, Measure.mapₗ_apply_of_measurable hreadout.measurable_mk,
    Measure.map_map measurable_fst hreadout.measurable_mk]
  have hfst : Prod.fst ∘ hreadout.mk (finiteStartLawReadout D T U S) =ᵐ[P.prod BM]
      (Prod.fst : BrownianStartSample Ω → Ω) := by
    filter_upwards [hreadout.ae_eq_mk] with p hp
    exact congrArg Prod.fst hp.symm
  -- The actual readout leaves the first coordinate unchanged.
  rw [Measure.map_congr hfst, Measure.map_fst_prod, measure_univ, one_smul]

omit [IsProbabilityMeasure P] in
/-- First-coordinate cylinders have mass `P A` in the finite-start law (`lm:tight`). -/
theorem finiteStartLaw_fst_preimage (S : Set.Iic T)
    (hreadout : AEMeasurable (finiteStartLawReadout D T U S) (P.prod BM))
    {A : Set Ω} (hA : MeasurableSet A) :
    finiteStartLaw P BM D T U S hreadout
      ((Prod.fst : FiniteStartLawSpace Ω D T → Ω) ⁻¹' A) = P A := by
  rw [← Measure.map_apply measurable_fst hA, finiteStartLaw_map_fst]

/-- The finite-start law has total mass one (`lm:tight`). -/
theorem finiteStartLaw_univ (S : Set.Iic T)
    (hreadout : AEMeasurable (finiteStartLawReadout D T U S) (P.prod BM)) :
    finiteStartLaw P BM D T U S hreadout Set.univ = 1 := by
  have hmass := finiteStartLaw_fst_preimage P BM D T U S hreadout MeasurableSet.univ
  simpa only [Set.preimage_univ, measure_univ] using hmass

/-- The finite-start joint law is a probability measure (`lm:tight`). -/
theorem finiteStartLaw_isProbabilityMeasure (S : Set.Iic T)
    (hreadout : AEMeasurable (finiteStartLawReadout D T U S) (P.prod BM)) :
    IsProbabilityMeasure (finiteStartLaw P BM D T U S hreadout) :=
  ⟨finiteStartLaw_univ P BM D T U S hreadout⟩

omit P BM U in
/-- The time measure of the subtype interval used for averaging in `lm:tight`
is the ordinary interval length. -/
theorem finiteStartCesaroLaw_time_mass (S : Set.Iio T) :
    ((Measure.comap Subtype.val (volume : Measure ℝ) : Measure (Set.Iic T)).restrict
      {R | S.1 ≤ R.1}) Set.univ = ENNReal.ofReal (T - S.1) := by
  -- The subtype interval maps exactly to the closed real interval.
  have hinterval : MeasurableSet {R : Set.Iic T | S.1 ≤ R.1} :=
    measurableSet_Ici.preimage measurable_subtype_coe
  have himage : (Subtype.val : Set.Iic T → ℝ) '' {R | S.1 ≤ R.1} =
      Set.Icc S.1 T := by
    ext r
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨hq, q.2⟩
    · intro hr
      exact ⟨⟨r, hr.2⟩, hr.1, rfl⟩
  rw [Measure.restrict_apply_univ,
    Measure.comap_apply _ Subtype.val_injective
      (fun _ hs => measurableSet_Iic.subtype_image hs) _ hinterval,
    himage, Real.volume_Icc]

variable
  (hreadout : ∀ R : Set.Iic T,
    AEMeasurable (finiteStartLawReadout D T U R) (P.prod BM))
  (hkernel : Measurable (fun R => finiteStartLaw P BM D T U R (hreadout R)))

omit [IsProbabilityMeasure P] in
/-- Averaging the finite-start laws preserves the mass of noise cylinders (`lm:tight`). -/
theorem finiteStartCesaroLaw_fst_preimage (S : Set.Iio T)
    {A : Set Ω} (hA : MeasurableSet A) :
    finiteStartCesaroLaw P BM D T U hreadout hkernel S
      ((Prod.fst : FiniteStartLawSpace Ω D T → Ω) ⁻¹' A) = P A := by
  -- On a noise cylinder the frozen kernel is constant in the starting time.
  have hcylinder (R : Set.Iic T) :
      finiteStartLawKernel P BM D T U hreadout hkernel R
        ((Prod.fst : FiniteStartLawSpace Ω D T → Ω) ⁻¹' A) = P A :=
    finiteStartLaw_fst_preimage P BM D T U R (hreadout R) hA
  rw [finiteStartCesaroLaw, Measure.smul_apply,
    Measure.bind_apply (measurable_fst hA)
      (finiteStartLawKernel P BM D T U hreadout hkernel).aemeasurable]
  simp_rw [hcylinder]
  rw [lintegral_const, finiteStartCesaroLaw_time_mass]
  -- The interval has finite, strictly positive length, so normalization cancels it.
  have hlength_pos : 0 < T - S.1 := sub_pos.mpr S.2
  have hlength_ne_zero : ENNReal.ofReal (T - S.1) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr hlength_pos)
  have hlength_ne_top : ENNReal.ofReal (T - S.1) ≠ ⊤ := ENNReal.ofReal_ne_top
  change (ENNReal.ofReal (T - S.1))⁻¹ * (P A * ENNReal.ofReal (T - S.1)) = P A
  rw [mul_left_comm, ENNReal.inv_mul_cancel hlength_ne_zero hlength_ne_top, mul_one]

omit [IsProbabilityMeasure P] in
/-- Every finite-window Cesàro law has noise marginal `P` (`lm:tight`). -/
theorem finiteStartCesaroLaw_map_fst (S : Set.Iio T) :
    (finiteStartCesaroLaw P BM D T U hreadout hkernel S).map
      (Prod.fst : FiniteStartLawSpace Ω D T → Ω) = P := by
  -- Equality on measurable cylinders identifies the pushforward measure.
  ext A hA
  rw [Measure.map_apply measurable_fst hA,
    finiteStartCesaroLaw_fst_preimage P BM D T U hreadout hkernel S hA]

/-- The normalized finite-window Cesàro law has total mass one (`lm:tight`). -/
theorem finiteStartCesaroLaw_univ (S : Set.Iio T) :
    finiteStartCesaroLaw P BM D T U hreadout hkernel S Set.univ = 1 := by
  have hmass := finiteStartCesaroLaw_fst_preimage P BM D T U hreadout hkernel S
    MeasurableSet.univ
  simpa only [Set.preimage_univ, measure_univ] using hmass

/-- The finite-window Cesàro laws in `lm:tight` are probability measures. -/
theorem finiteStartCesaroLaw_isProbabilityMeasure (S : Set.Iio T) :
    IsProbabilityMeasure (finiteStartCesaroLaw P BM D T U hreadout hkernel S) :=
  ⟨finiteStartCesaroLaw_univ P BM D T U hreadout hkernel S⟩

end KPZErgodicity

end
