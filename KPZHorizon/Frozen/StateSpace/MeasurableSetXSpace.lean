-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.StateSpace.XSpace
import KPZHorizon.StateSpace

@[expose] public section

open MeasureTheory PathLaws.Queues

namespace KPZHorizon

theorem measurableSet_xSpace (n : ℕ) (A : Set ℝ) (hA : MeasurableSet A) :
    MeasurableSet (xSpace n A) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.measurableSet_xSpace_provider n A hA
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
