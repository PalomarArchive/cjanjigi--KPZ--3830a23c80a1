-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import ExtremeDecomposition.Frozen.Limits.SupportSystem.IsBSpace
import ExtremeDecomposition.Provider.Limits.SupportSystem.UnitIntervalIsBSpace

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

theorem unitInterval_isBSpace : IsBSpace unitInterval :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.unitInterval_isBSpace_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
