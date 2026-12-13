module

public import KPZErgodicity.AppendixC.Provider.Extension.SampleProbability
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
import GreensCDRP.Noise.SigmaBasic
import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-! Retractions onto the regular sampling domain used in `b419`. -/

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory ProbabilityTheory Filter

/-- `b419`: the translated physical-path domain admits a measurable retraction
which preserves the sampling law and is measurable in each future slab. -/
theorem exists_future_sample_retraction
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (M : SHEModel Ω) (U τ : ℝ) :
    ∃ r : Ω → ShiftedSample M τ,
      MeasurePreserving r M.probability (shiftedProbability M τ) ∧
      Measurable[GreensCDRP.noiseSigma M.probability M.noise U ⊤ (EReal.coe_lt_top U),
        (GreensCDRP.noiseSigma M.probability M.noise U ⊤ (EReal.coe_lt_top U)).comap
          (Subtype.val : ShiftedSample M τ → Ω)] r ∧
      ∀ ω : ShiftedSample M τ, r ω.1 = ω := by
  classical
  let := M.isProbability
  let A := GreensCDRP.noiseSigma M.probability M.noise U ⊤ (EReal.coe_lt_top U)
  let : MeasurableSpace Ω := mΩ
  let q := fun ω => IsRegularSample M (M.noiseShift τ ω)
  have hq : MeasurableSet {ω | q ω} := ((sample_probability_provider M).2.2.2 τ).1
  have hfull : ∀ᵐ ω ∂M.probability, q ω :=
    (M.shiftPreserving τ).quasiMeasurePreserving.ae (physical_solution_regular_ae_provider M)
  -- The augmented future field contains the exceptional null set.
  have hqA : MeasurableSet[A] {ω | q ω} := by
    apply MeasurableSet.of_compl
    apply GreensCDRP.nullSigmaAlgebra_le_noiseSigma M.probability M.noise U ⊤ _
    exact MeasurableSpace.measurableSet_generateFrom ⟨hq.compl, ae_iff.mp hfull⟩
  obtain ⟨ω₀, hω₀⟩ := hfull.exists
  let r : Ω → ShiftedSample M τ := fun ω =>
    if h : q ω then ⟨ω, h⟩ else ⟨ω₀, hω₀⟩
  have hrval : (fun ω => (r ω).1) = fun ω => if q ω then ω else ω₀ := by
    funext ω
    by_cases h : q ω
    · simp only [r, dite_eq_left h, ite_eq_left h]
    · simp only [r, dite_eq_right h, ite_eq_right h]
  have hr : Measurable r := by
    apply measurable_comap_iff.mpr
    change Measurable (fun ω => (r ω).1)
    rw [hrval]
    exact Measurable.ite hq measurable_id measurable_const
  have hrA : Measurable[A, A.comap Subtype.val] r := by
    apply measurable_comap_iff.mpr
    change Measurable[A, A] (fun ω => (r ω).1)
    rw [hrval]
    exact Measurable.ite hqA measurable_id measurable_const
  have hfix (ω : ShiftedSample M τ) : r ω.1 = ω := by
    dsimp only [r]
    exact dite_eq_left ω.2
  refine ⟨r, ⟨hr, ?_⟩, hrA, hfix⟩
  -- Compare laws after inclusion of the full-measure subtype.
  apply (MeasurableEmbedding.subtype_coe hq).map_injective
  calc
    _ = Measure.map (Subtype.val ∘ r) M.probability :=
      Measure.map_map (measurable_subtype_coe :
        Measurable (Subtype.val : ShiftedSample M τ → Ω)) hr
    _ = Measure.map id M.probability := by
      apply Measure.map_congr
      filter_upwards [hfull] with ω hω
      exact congrArg Subtype.val (hfix ⟨ω, hω⟩)
    _ = M.probability := Measure.map_id
    _ = _ := ((sample_probability_provider M).2.2.2 τ).2.2.symm

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- `b419`: a measurable retraction to the shifted regular domain changes no
sample almost surely and remains measurable in the augmented future slab. -/
theorem shifted_sample_retraction (M : SHEModel Ω) (S τ : ℝ) :
    ∃ r : Ω → ShiftedSample M τ,
      Measurable r ∧
      Measure.map r M.probability = shiftedProbability M τ ∧
      (∀ᵐ ω ∂M.probability, (r ω).1 = ω) ∧
      Measurable[
        GreensCDRP.noiseSigma M.probability M.noise ((S + τ : ℝ) : EReal) ⊤
          (EReal.coe_lt_top (S + τ)),
        MeasurableSpace.comap (Subtype.val : ShiftedSample M τ → Ω)
          (GreensCDRP.noiseSigma M.probability M.noise ((S + τ : ℝ) : EReal) ⊤
            (EReal.coe_lt_top (S + τ)))] r := by
  obtain ⟨r, hr, hrA, hfix⟩ := exists_future_sample_retraction M (S + τ) τ
  refine ⟨r, hr.measurable, hr.map_eq, ?_, hrA⟩
  -- The literal subtype fixed-point property also fixes almost every raw sample.
  have hfull := (M.shiftPreserving τ).quasiMeasurePreserving.ae
    (physical_solution_regular_ae_provider M)
  filter_upwards [hfull] with ω hω
  exact congrArg Subtype.val (hfix ⟨ω, hω⟩)

end KPZErgodicity.AppendixCExtension
