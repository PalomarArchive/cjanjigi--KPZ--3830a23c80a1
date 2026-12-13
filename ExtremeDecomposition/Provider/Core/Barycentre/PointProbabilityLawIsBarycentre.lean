module

public import ExtremeDecomposition.Frozen.Core.Barycentre.IsBarycentre
public import ExtremeDecomposition.Frozen.Core.Barycentre.PointProbability

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- Dynkin §2.3(iii), (2.3): pushing a probability forward by the point-probability
map gives a representing law whose barycentre is the original probability. -/
theorem pointProbability_law_isBarycentre_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) :
    Measurable (fun ω : Ω => (⟨pointProbability ω, Set.mem_univ _⟩ :
      (Set.univ : Set (ProbabilityMeasure Ω)))) ∧
    ∃ μ : ProbabilityMeasure (Set.univ : Set (ProbabilityMeasure Ω)),
      (μ : Measure (Set.univ : Set (ProbabilityMeasure Ω))) =
        Measure.map (fun ω : Ω => (⟨pointProbability ω, Set.mem_univ _⟩ :
          (Set.univ : Set (ProbabilityMeasure Ω)))) (P : Measure Ω) ∧
      IsBarycentre Set.univ μ P := by
  -- The Dirac map is measurable because each measurable-event evaluation is an indicator.
  have hpoint : Measurable (pointProbability : Ω → ProbabilityMeasure Ω) :=
    Measure.measurable_dirac.subtype_mk
  have hmap : Measurable (fun ω : Ω => (⟨pointProbability ω, Set.mem_univ _⟩ :
      (Set.univ : Set (ProbabilityMeasure Ω)))) := hpoint.subtype_mk
  refine ⟨hmap, P.map _, rfl, ?_⟩
  intro A hA
  -- Evaluation on a measurable event is measurable also on the trace subtype.
  have heval : Measurable (fun R : (Set.univ : Set (ProbabilityMeasure Ω)) =>
      (R.val : Measure Ω) A) :=
    (Measure.measurable_coe hA).comp (measurable_subtype_coe.comp measurable_subtype_coe)
  refine ⟨heval, ?_⟩
  -- Change variables in (2.3), then integrate the indicator of the event.
  rw [ProbabilityMeasure.toMeasure_map, lintegral_map heval hmap]
  change (P : Measure Ω) A = ∫⁻ ω, Measure.dirac ω A ∂(P : Measure Ω)
  simp only [Measure.dirac_apply' _ hA, lintegral_indicator_one hA]

end ExtremeDecomposition

end
