-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsBarycentre
public import ExtremeDecomposition.Frozen.Core.Held.PointProbabilityToZeroOneLaws
import ExtremeDecomposition.Provider.Core.Held.PointProbabilityToZeroOneLawsLawIsBarycentre

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

theorem pointProbabilityToZeroOneLaws_law_isBarycentre {Ω : Type*}
    [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) :
    Measurable (pointProbabilityToZeroOneLaws : Ω → zeroOneLaws) ∧
      IsBarycentre zeroOneLaws (P.map pointProbabilityToZeroOneLaws) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.pointProbabilityToZeroOneLaws_law_isBarycentre_provider P
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
