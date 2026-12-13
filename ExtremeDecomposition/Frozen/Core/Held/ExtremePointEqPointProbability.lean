-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsExtremePoint
public import ExtremeDecomposition.Frozen.Core.Barycentre.PointProbability
import ExtremeDecomposition.Provider.Core.Held.ExtremePointEqPointProbability

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

theorem extremePoint_eq_pointProbability {Ω : Type*} [m : MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω] (P : ProbabilityMeasure Ω)
    (hP : IsExtremePoint Set.univ P) :
    ∃ ω : Ω, P = pointProbability ω :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.extremePoint_eq_pointProbability_provider P hP
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
