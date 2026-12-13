-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsBarycentre
public import ExtremeDecomposition.Frozen.Core.Barycentre.PointProbability
import ExtremeDecomposition.Provider.Core.Barycentre.PointProbabilityLawIsBarycentre

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

theorem pointProbability_law_isBarycentre {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) :
    Measurable (fun ω : Ω => (⟨pointProbability ω, Set.mem_univ _⟩ :
      (Set.univ : Set (ProbabilityMeasure Ω)))) ∧
    ∃ μ : ProbabilityMeasure (Set.univ : Set (ProbabilityMeasure Ω)),
      (μ : Measure (Set.univ : Set (ProbabilityMeasure Ω))) =
        Measure.map (fun ω : Ω => (⟨pointProbability ω, Set.mem_univ _⟩ :
          (Set.univ : Set (ProbabilityMeasure Ω)))) (P : Measure Ω) ∧
      IsBarycentre Set.univ μ P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.pointProbability_law_isBarycentre_provider P
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
