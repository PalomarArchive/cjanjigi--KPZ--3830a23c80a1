module

public import KPZErgodicity.Frozen.AppendixC.Extension.SampleProbabilityDefinition
public import KPZErgodicity.Frozen.AppendixC.Extension.ShiftedProbability
public import KPZErgodicity.Frozen.AppendixC.Extension.ShiftSample
public import KPZErgodicity.AppendixC.Provider.Extension.PhysicalSolutionRegularAe
public import Mathlib.MeasureTheory.Measure.NullMeasurable

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- Companion `thm:jcont` and completeness in `sec:prob-space`: the regular
sample domain and each fixed translate carry the original probability law. -/
theorem sample_probability_provider {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) :
    MeasurableSet {ω | IsRegularSample M ω} ∧ IsProbabilityMeasure (sampleProbability M) ∧
    Measure.map (Subtype.val : Sample M → Ω) (sampleProbability M) = M.probability ∧
    ∀ u, MeasurableSet {ω | IsRegularSample M (M.noiseShift u ω)} ∧
      IsProbabilityMeasure (shiftedProbability M u) ∧
      Measure.map (Subtype.val : ShiftedSample M u → Ω) (shiftedProbability M u) =
        M.probability := by
  let := M.isProbability
  let := M.complete
  -- Completeness makes the exact conull physical-path domain measurable.
  have hfull := physical_solution_regular_ae_provider M
  have hset : MeasurableSet {ω | IsRegularSample M ω} :=
    (measurableSet_of_null (ae_iff.mp hfull)).of_compl
  have hprob : IsProbabilityMeasure (sampleProbability M) :=
    (show MeasurableEmbedding (Subtype.val : Sample M → Ω) from MeasurableEmbedding.subtype_coe hset).isProbabilityMeasure_comap
      (by
        filter_upwards [hfull] with ω hω
        exact ⟨⟨ω, hω⟩, rfl⟩)
  have hmap : Measure.map (Subtype.val : Sample M → Ω) (sampleProbability M) =
      M.probability := by
    exact ((show MeasurableEmbedding (Subtype.val : Sample M → Ω) from MeasurableEmbedding.subtype_coe hset).map_comap M.probability).trans
      (Measure.restrict_eq_self_of_ae_mem
        (by
        filter_upwards [hfull] with ω hω
        exact ⟨⟨ω, hω⟩, rfl⟩))
  refine ⟨hset, hprob, hmap, ?_⟩
  intro u
  -- Pull the same full-measure domain back by the fixed source automorphism.
  have hshiftset := hset.preimage (M.noiseShift u).measurable
  have hshiftfull : ∀ᵐ ω ∂M.probability, IsRegularSample M (M.noiseShift u ω) :=
    (M.shiftPreserving u).quasiMeasurePreserving.ae hfull
  refine ⟨hshiftset, ?_, ?_⟩
  · exact (show MeasurableEmbedding (Subtype.val : ShiftedSample M u → Ω) from MeasurableEmbedding.subtype_coe hshiftset).isProbabilityMeasure_comap
      (by
        filter_upwards [hshiftfull] with ω hω
        exact ⟨⟨ω, hω⟩, rfl⟩)
  · exact ((show MeasurableEmbedding (Subtype.val : ShiftedSample M u → Ω) from MeasurableEmbedding.subtype_coe hshiftset).map_comap M.probability).trans
      (Measure.restrict_eq_self_of_ae_mem
        (by
        filter_upwards [hshiftfull] with ω hω
        exact ⟨⟨ω, hω⟩, rfl⟩))

/-- `b419`: the fixed shift between the guarded sample domains preserves their laws. -/
theorem shiftSample_measurePreserving {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) (u : ℝ) :
    MeasurePreserving (shiftSample M u)
      (shiftedProbability M u) (sampleProbability M) := by
  obtain ⟨hset, _, hmap, hshift⟩ := sample_probability_provider M
  have hmeas : Measurable (shiftSample M u) :=
    ((M.noiseShift u).measurable.comp measurable_subtype_coe).subtype_mk
  refine ⟨hmeas, ?_⟩
  -- Compare the laws after the measurable inclusion of the regular domain.
  apply (show MeasurableEmbedding (Subtype.val : Sample M → Ω) from MeasurableEmbedding.subtype_coe hset).map_injective
  rw [Measure.map_map (measurable_subtype_coe : Measurable (Subtype.val : Sample M → Ω)) hmeas, hmap]
  change Measure.map ((M.noiseShift u) ∘ (Subtype.val : ShiftedSample M u → Ω))
    (shiftedProbability M u) = M.probability
  rw [← Measure.map_map (M.noiseShift u).measurable measurable_subtype_coe,
    (hshift u).2.2, (M.shiftPreserving u).map_eq]

end KPZErgodicity.AppendixCExtension

end
