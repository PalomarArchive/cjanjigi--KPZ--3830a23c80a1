-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsSeparableClass
public import ExtremeDecomposition.Frozen.Limits.SupportSystem.IsBSpace
import ExtremeDecomposition.Provider.Limits.SupportSystem.IsBSpaceIsSeparableClass

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

theorem IsBSpace.isSeparableClass {Ω : Type*} [m : MeasurableSpace Ω]
    (hΩ : IsBSpace Ω) : IsSeparableClass (Set.univ : Set (ProbabilityMeasure Ω)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.IsBSpace.isSeparableClass_provider hΩ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
