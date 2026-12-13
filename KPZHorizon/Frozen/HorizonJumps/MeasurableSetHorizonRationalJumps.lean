-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.Horizon.HorizonFullEvent
public import KPZHorizon.Frozen.HorizonJumps.HorizonRationalJumpEvent
import KPZHorizon.Provider.HorizonJumps.MeasurableSetHorizonRationalJumps

@[expose] public section

open MeasureTheory

namespace KPZHorizon

theorem measurableSet_horizon_rational_jumps :
    MeasurableSet (horizon_full_event ∩ horizonRationalJumpEvent) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.measurableSet_horizon_rational_jumps_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
