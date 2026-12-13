-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.QueueChain.ZeroSlopeDriver
public import KPZHorizon.Frozen.QueueChain.IsStandardDriverLaw
public import KPZHorizon.QueueChain

@[expose] public section

open MeasureTheory

namespace KPZHorizon

theorem standard_driver_law_exists_unique :
    ∃! W : Measure ZeroSlopeDriver, is_standard_driver_law W :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.standard_driver_law_exists_unique_provider
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end

-- FROZEN_ANCHOR_SUFFIX_END
