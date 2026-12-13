module

public import ExtremeDecomposition.Frozen.Core.Decomposition.IsKernelLaw
public import ExtremeDecomposition.Proofs.BarycentreBind

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace ExtremeDecomposition

/-- Dynkin (3.3) and (3.12): almost-sure membership of the kernel rows defines
a probability law on the trace class, whose barycentre is the kernel mixture. -/
theorem exists_kernelLaw_bind {Ω : Type*} [MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) (Q : MarkovKernel Ω)
    (P : ProbabilityMeasure Ω)
    (hrows : ∀ᵐ ω ∂(P : Measure Ω), kernelRow Q ω ∈ M) :
    ∃ (μ : ProbabilityMeasure M) (R : ProbabilityMeasure Ω),
      IsKernelLaw M Q P μ ∧ IsBarycentre M μ R ∧
        (R : Measure Ω) = (P : Measure Ω).bind Q.val := by
  -- Patch on a P-null set using a row in M, as in the trace construction for (3.3).
  have hrow : Measurable (kernelRow Q) := Q.val.measurable.subtype_mk
  have hM : M.Nonempty := by
    obtain ⟨ω, hω⟩ := hrows.exists
    exact ⟨kernelRow Q ω, hω⟩
  obtain ⟨g, hg, hgM, heq⟩ := hrow.aemeasurable.exists_ae_eq_range_subset hrows hM
  let f : Ω → M := fun ω => ⟨g ω, hgM (mem_range_self ω)⟩
  have hf : Measurable f := hg.subtype_mk
  have hfrow : ∀ᵐ ω ∂(P : Measure Ω), (f ω).val = kernelRow Q ω := heq.symm
  let μ : ProbabilityMeasure M := P.map f
  -- The trace inverse images agree a.e. with measurable inverse images of f.
  have hlaw : IsKernelLaw M Q P μ := by
    intro Γ hΓ
    have hpre : f ⁻¹' Γ =ᵐ[(P : Measure Ω)]
        {ω : Ω | ∃ R : M, R ∈ Γ ∧ kernelRow Q ω = R.val} := by
      filter_upwards [hfrow] with ω hω
      apply propext
      constructor
      · intro hmem
        exact ⟨f ω, hmem, hω.symm⟩
      · rintro ⟨R, hR, hrowR⟩
        have hsub : f ω = R := Subtype.ext (hω.trans hrowR)
        change f ω ∈ Γ
        exact hsub.symm ▸ hR
    refine ⟨(hf hΓ).nullMeasurableSet.congr hpre, ?_⟩
    exact (P.map_apply' hf.aemeasurable hΓ).trans (measure_congr hpre)
  -- The mixture is a probability because every row has mass one.
  have hprob : IsProbabilityMeasure ((P : Measure Ω).bind Q.val) :=
    isProbabilityMeasure_bind Q.val.aemeasurable
      (ae_of_all _ Q.property.isProbabilityMeasure)
  let R : ProbabilityMeasure Ω := ⟨(P : Measure Ω).bind Q.val, hprob⟩
  refine ⟨μ, R, hlaw, ?_, rfl⟩
  -- Apply (3.12) to row evaluations and use the barycentre/bind identity.
  apply (isBarycentre_iff_eq_bind_provider M μ R).2
  have hcoe : Measurable (fun S : M => (S.val : Measure Ω)) :=
    measurable_subtype_coe.comp measurable_subtype_coe
  apply Measure.ext
  intro A hA
  change ((P : Measure Ω).bind Q.val) A =
    ((P.map f : Measure M).bind (fun S : M => (S.val : Measure Ω))) A
  rw [Measure.bind_apply hA Q.val.aemeasurable, Measure.bind_apply hA hcoe.aemeasurable,
    ProbabilityMeasure.toMeasure_map,
    lintegral_map (show Measurable (fun S : M => (S.val : Measure Ω) A) from
      (Measure.measurable_coe hA).comp hcoe) hf]
  apply lintegral_congr_ae
  filter_upwards [hfrow] with ω hω
  exact congrArg (fun S : ProbabilityMeasure Ω => (S : Measure Ω) A) hω.symm

end ExtremeDecomposition

end
