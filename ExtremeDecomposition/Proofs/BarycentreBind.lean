module

public import ExtremeDecomposition.Frozen.Core.Barycentre.IsBarycentre

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- Dynkin §2.2, (2.1), specialized to probabilities as in §2.3: the barycentre
identity on measurable events is equality with the Giry mixture. -/
theorem isBarycentre_iff_eq_bind_provider {Ω : Type*} [MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) (μ : ProbabilityMeasure M)
    (P : ProbabilityMeasure Ω) :
    IsBarycentre M μ P ↔
      (P : Measure Ω) = (μ : Measure M).bind (fun R : M => (R.val : Measure Ω)) := by
  -- Giry evaluation is measurable on the trace class of probability measures.
  have hrows : Measurable (fun R : M => (R.val : Measure Ω)) :=
    measurable_subtype_coe.comp measurable_subtype_coe
  have heval (A : Set Ω) (hA : MeasurableSet A) :
      Measurable (fun R : M => (R.val : Measure Ω) A) :=
    (Measure.measurable_coe hA).comp hrows
  -- Formula (2.1) identifies the measures by their measurable event evaluations.
  constructor
  · intro h
    apply Measure.ext
    intro A hA
    have hformula := (h A hA).2
    exact hformula.trans (Measure.bind_apply hA hrows.aemeasurable).symm
  · intro h A hA
    refine ⟨heval A hA, ?_⟩
    rw [h, Measure.bind_apply hA hrows.aemeasurable]

end ExtremeDecomposition

end
