-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import ExtremeDecomposition.Frozen.Limits.SupportSystem.IsSupportSystem
public import ExtremeDecomposition.Frozen.Limits.SupportSystem.UnitIntervalMonomials
import ExtremeDecomposition.Provider.Limits.SupportSystem.UnitIntervalMonomialsIsSupportSystem

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

theorem unitIntervalMonomials_isSupportSystem :
    IsSupportSystem unitIntervalMonomials :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.unitIntervalMonomials_isSupportSystem_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
