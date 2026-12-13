-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import ExtremeDecomposition.Frozen.Limits.SupportSystem.IsBSpace
import ExtremeDecomposition.Provider.Limits.SupportSystem.IsBSpaceOfStandardBorelSpace

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

theorem isBSpace_of_standardBorelSpace {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] : IsBSpace Ω :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.isBSpace_of_standardBorelSpace_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
