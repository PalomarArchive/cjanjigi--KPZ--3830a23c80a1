-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import ExtremeDecomposition.Frozen.Core.Barycentre.IsExtremePoint
public import ExtremeDecomposition.Frozen.Core.Barycentre.PointProbability
import ExtremeDecomposition.Provider.Core.Barycentre.PointProbabilityIsExtremePoint

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

theorem pointProbability_isExtremePoint {Ω : Type*} [MeasurableSpace Ω] (ω : Ω) :
    IsExtremePoint Set.univ (pointProbability ω) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.pointProbability_isExtremePoint_provider ω
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
