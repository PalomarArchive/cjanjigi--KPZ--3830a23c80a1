-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import ExtremeDecomposition.Frozen.Limits.SupportSystem.IsSupportSystem
import ExtremeDecomposition.Provider.Limits.SupportSystem.IsSupportSystemGenerates

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

theorem IsSupportSystem.generates {Ω : Type*} [m : MeasurableSpace Ω]
    (W : Set (Ω → ℝ)) (hW : IsSupportSystem W) :
    (⨆ f : W, MeasurableSpace.comap f.val inferInstance) = m :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.IsSupportSystem.generates_provider W hW
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
