-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsSeparableClass
import ExtremeDecomposition.Provider.Core.Sufficiency.AllProbabilitiesIsSeparableClass

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

theorem all_probabilities_isSeparableClass {Ω : Type*} [m : MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω] :
    IsSeparableClass (Set.univ : Set (@ProbabilityMeasure Ω m)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.all_probabilities_isSeparableClass_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
