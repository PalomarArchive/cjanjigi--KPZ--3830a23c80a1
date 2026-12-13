-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsExtremePoint
public import ExtremeDecomposition.Frozen.Core.Held.ZeroOneLaws
import ExtremeDecomposition.Provider.Core.Held.IsExtremePointAllProbabilitiesIffMemZeroOneLaws

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

theorem isExtremePoint_all_probabilities_iff_mem_zeroOneLaws {Ω : Type*}
    [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) :
    IsExtremePoint Set.univ P ↔ P ∈ zeroOneLaws :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.isExtremePoint_all_probabilities_iff_mem_zeroOneLaws_provider P
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
