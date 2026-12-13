-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsConvexClass
import ExtremeDecomposition.Provider.Core.Barycentre.AllProbabilitiesIsConvexClass

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

theorem all_probabilities_isConvexClass {Ω : Type*} [MeasurableSpace Ω] :
    IsConvexClass (Set.univ : Set (ProbabilityMeasure Ω)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.all_probabilities_isConvexClass_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
