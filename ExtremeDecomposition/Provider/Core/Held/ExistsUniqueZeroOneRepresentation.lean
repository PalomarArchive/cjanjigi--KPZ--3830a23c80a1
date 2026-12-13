module

public import ExtremeDecomposition.Provider.Core.Held.PointProbabilityToZeroOneLawsLawIsBarycentre
public import ExtremeDecomposition.Provider.Core.Held.ZeroOneRepresentationEqPointProbabilityLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- Dynkin §2.3(iii), (v)–(vi), in the approved zero-one formulation:
every probability has exactly one representing law on the trace space of zero-one laws. -/
theorem existsUnique_zeroOne_representation_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) :
    ∃! μ : ProbabilityMeasure (zeroOneLaws : Set (ProbabilityMeasure Ω)),
      IsBarycentre zeroOneLaws μ P := by
  -- Formula (2.3) supplies the representing law, as in §2.3(iii).
  have hpoint := pointProbabilityToZeroOneLaws_law_isBarycentre_provider P
  refine ⟨P.map pointProbabilityToZeroOneLaws, hpoint.2, ?_⟩
  intro μ hμ
  -- Section 2.3(v) identifies its underlying measure with the point-probability law.
  have hmeasure := zeroOne_representation_eq_pointProbability_law_provider P μ hμ
  -- Equality of underlying measures gives uniqueness of the probability law in (vi).
  apply ProbabilityMeasure.toMeasure_injective
  simpa only [ProbabilityMeasure.toMeasure_map] using hmeasure

end ExtremeDecomposition

end
