-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.StateSpace.ASpace
import KPZHorizon.StateSpace

@[expose] public section

open MeasureTheory PathLaws.Queues

namespace KPZHorizon

theorem measurableSet_aSpace (n : ℕ) (A : Set ℝ) (hA : MeasurableSet A) :
    MeasurableSet (aSpace n A) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.measurableSet_aSpace_provider n A hA
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
