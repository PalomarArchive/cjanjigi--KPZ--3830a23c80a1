module

public import ExtremeDecomposition.Frozen.Core.Barycentre.IsBarycentre
public import ExtremeDecomposition.Frozen.Core.Held.PointProbabilityToZeroOneLaws

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- Dynkin §2.3(iii), (2.3): the law of point probabilities on the trace space
of zero-one laws has the original probability as its barycentre. -/
theorem pointProbabilityToZeroOneLaws_law_isBarycentre_provider {Ω : Type*}
    [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) :
    Measurable (pointProbabilityToZeroOneLaws : Ω → zeroOneLaws) ∧
      IsBarycentre zeroOneLaws (P.map pointProbabilityToZeroOneLaws) P := by
  -- The measurable Dirac map lifts to the trace space of zero-one laws.
  have hpoint : Measurable (pointProbability : Ω → ProbabilityMeasure Ω) :=
    Measure.measurable_dirac.subtype_mk
  have hmap : Measurable (pointProbabilityToZeroOneLaws : Ω → zeroOneLaws) :=
    hpoint.subtype_mk
  refine ⟨hmap, ?_⟩
  intro A hA
  -- Event evaluation remains measurable on the trace space.
  have heval : Measurable (fun R : (zeroOneLaws : Set (ProbabilityMeasure Ω)) =>
      (R.val : Measure Ω) A) :=
    (Measure.measurable_coe hA).comp (measurable_subtype_coe.comp measurable_subtype_coe)
  refine ⟨heval, ?_⟩
  -- Formula (2.3) reduces the mixture to the integral of the event indicator.
  rw [ProbabilityMeasure.toMeasure_map, lintegral_map heval hmap]
  change (P : Measure Ω) A = ∫⁻ ω, Measure.dirac ω A ∂(P : Measure Ω)
  simp only [Measure.dirac_apply' _ hA, lintegral_indicator_one hA]

end ExtremeDecomposition

end
