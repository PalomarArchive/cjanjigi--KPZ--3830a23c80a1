-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Barycentre.ExtremePoints
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsConcentratedOn
public import ExtremeDecomposition.Frozen.Core.Barycentre.PointProbability
import ExtremeDecomposition.Provider.Core.Held.PointProbabilityLawIsConcentratedOn

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

theorem pointProbability_law_isConcentratedOn {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω] (P : ProbabilityMeasure Ω) :
    IsConcentratedOn
      (P.map (fun ω : Ω => (⟨pointProbability ω, Set.mem_univ _⟩ :
        (Set.univ : Set (ProbabilityMeasure Ω)))))
      {R | R.val ∈ extremePoints Set.univ} :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.pointProbability_law_isConcentratedOn_provider P
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
