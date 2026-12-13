-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.Horizon.HorizonFullEvent
public import KPZHorizon.Frozen.HorizonJumps.HorizonRationalJumpEvent
public import KPZHorizon.Frozen.HorizonJumps.HorizonJumpEvent
import KPZHorizon.Provider.HorizonJumps.HorizonRationalJumpsIff

@[expose] public section

open MeasureTheory

namespace KPZHorizon

theorem horizon_rational_jumps_iff (F : HorizonPath) (hF : F ∈ horizon_full_event) :
    F ∈ horizonRationalJumpEvent ↔ F ∈ horizonJumpEvent :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.horizon_rational_jumps_iff_provider F hF
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
