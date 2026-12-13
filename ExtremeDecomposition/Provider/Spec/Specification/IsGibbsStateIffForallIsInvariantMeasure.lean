module

public import ExtremeDecomposition.Frozen.Core.KernelInvariance.IsInvariantMeasure
public import ExtremeDecomposition.Frozen.Spec.Specification.Specification
public import ExtremeDecomposition.Frozen.Spec.Specification.IsGibbsState
public import ExtremeDecomposition.Provider.Core.KernelInvariance.InvariantFieldPreservesConditionalExpectations

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ProbabilityTheory

namespace ExtremeDecomposition

/-- Dynkin §5.1 after (5.1): Gibbs states are exactly the probability measures
invariant under every specification kernel, using 5.1.C–D and Lemma 3.1
with the corrected readings DY-E05 and DY-E07. -/
theorem isGibbsState_iff_forall_isInvariantMeasure_provider {L Ω : Type*}
    [PartialOrder L] [MeasurableSpace Ω] (spec : Specification L Ω)
    (P : ProbabilityMeasure Ω) :
    IsGibbsState spec P ↔ ∀ Λ : L, IsInvariantMeasure (spec.kernel Λ) P := by
  classical
  constructor
  · intro hG Λ
    let : IsMarkovKernel (spec.kernel Λ).val := (spec.kernel Λ).property
    let : IsProbabilityMeasure ((P : Measure Ω).bind (spec.kernel Λ).val) :=
      isProbabilityMeasure_bind (spec.kernel Λ).val.aemeasurable
        (ae_of_all _ (fun ω => (spec.kernel Λ).property.isProbabilityMeasure ω))
    intro A hA
    refine ⟨(spec.kernel Λ).val.measurable_coe hA, ?_⟩
    -- Integrate the Gibbs equation (5.1) for the indicator of A.
    have hbounded : IsBoundedMeasurable inferInstance
        (A.indicator (fun _ : Ω => (1 : ℝ))) := by
      refine ⟨measurable_const.indicator hA, 1, fun ω => ?_⟩
      by_cases hω : ω ∈ A <;> simp [hω]
    obtain ⟨Pf, haction, _, hconditional⟩ := hG _ hbounded Λ
    have hrow : Pf = fun ω => ((spec.kernel Λ).val ω A).toReal := by
      funext ω
      exact (haction ω).2.trans (integral_indicator_one hA)
    rw [hrow] at hconditional
    -- Convert indicator integrals to probabilities and identify the mixture.
    rw [← Measure.bind_apply hA (spec.kernel Λ).val.aemeasurable]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    calc
      ((P : Measure Ω) A).toReal =
          ∫ ω, A.indicator (fun _ : Ω => (1 : ℝ)) ω ∂(P : Measure Ω) :=
        (integral_indicator_one hA).symm
      _ = ∫ ω, (P : Measure Ω)[A.indicator (fun _ : Ω => (1 : ℝ)) |
          spec.field Λ] ω ∂(P : Measure Ω) := (integral_condExp (spec.field_le Λ)).symm
      _ = ∫ ω, ((spec.kernel Λ).val ω A).toReal ∂(P : Measure Ω) :=
        integral_congr_ae hconditional
      _ = (((P : Measure Ω).bind (spec.kernel Λ).val) A).toReal := by
        rw [integral_toReal ((spec.kernel Λ).val.measurable_coe hA).aemeasurable
          (ae_of_all _ (fun ω => measure_lt_top ((spec.kernel Λ).val ω) A)),
          Measure.bind_apply hA (spec.kernel Λ).val.aemeasurable]
  · intro hinv f hf Λ
    -- Condition 5.1.D fixes indicators of events in the specification field.
    have hfield : ∀ A : Set Ω, MeasurableSet[spec.field Λ] A →
        IsQInvariant (spec.kernel Λ) A := by
      intro A hA
      have hbounded : IsBoundedMeasurable (spec.field Λ)
          (A.indicator (fun _ : Ω => (1 : ℝ))) := by
        refine ⟨measurable_const.indicator hA, 1, fun ω => ?_⟩
        by_cases hω : ω ∈ A <;> simp [hω]
      exact ⟨spec.field_le Λ A hA, spec.identity_on_field Λ _ hbounded⟩
    -- Lemma 3.1, (3.19), preserves conditional expectation on this field.
    have hpreserves := invariantField_preservesConditionalExpectations_provider
      (spec.kernel Λ) (spec.field Λ) (spec.field_le Λ) hfield P (hinv Λ)
    obtain ⟨Qf, hQf, hfint, hQfint, hconditional⟩ := hpreserves.2 f hf
    -- Condition 5.1.C gives the same kernel output measurable in that field.
    obtain ⟨Pf, hPf, hmeasurable⟩ := spec.output_measurable Λ f hf
    have hsame : Qf = Pf := by
      funext ω
      exact (hQf ω).2.trans (hPf ω).2.symm
    subst Qf
    have hfixed : (P : Measure Ω)[Pf | spec.field Λ] = Pf :=
      condExp_of_stronglyMeasurable (spec.field_le Λ)
        hmeasurable.1.stronglyMeasurable hQfint
    rw [hfixed] at hconditional
    exact ⟨Pf, hPf, hfint, hconditional⟩

end ExtremeDecomposition

end
