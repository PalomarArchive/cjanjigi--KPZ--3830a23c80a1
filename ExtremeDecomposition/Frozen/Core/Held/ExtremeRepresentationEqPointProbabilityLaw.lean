-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Barycentre.ExtremePoints
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsConcentratedOn
public import ExtremeDecomposition.Frozen.Core.Barycentre.PointProbability
import ExtremeDecomposition.Provider.Core.Held.ExtremeRepresentationEqPointProbabilityLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

theorem extreme_representation_eq_pointProbability_law {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω] (P : ProbabilityMeasure Ω)
    (μ : ProbabilityMeasure (Set.univ : Set (ProbabilityMeasure Ω)))
    (hμ : IsConcentratedOn μ {R | R.val ∈ extremePoints Set.univ})
    (hP : IsBarycentre Set.univ μ P) :
    (μ : Measure (Set.univ : Set (ProbabilityMeasure Ω))) =
      Measure.map (fun ω : Ω => (⟨pointProbability ω, Set.mem_univ _⟩ :
        (Set.univ : Set (ProbabilityMeasure Ω)))) (P : Measure Ω) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.extreme_representation_eq_pointProbability_law_provider P μ hμ hP
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
