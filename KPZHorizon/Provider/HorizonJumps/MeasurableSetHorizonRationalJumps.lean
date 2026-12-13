module

public import KPZHorizon.HorizonJumps.RationalEvent

@[expose] public section

namespace KPZHorizon

/-- H `thm:jumps_every_edge`, KH-E5: measurability of the rational jump event
intersected with the horizon full event. -/
theorem measurableSet_horizon_rational_jumps_provider :
    MeasurableSet (horizon_full_event ∩ horizonRationalJumpEvent) :=
  measurableSet_horizon_rational_jumps_impl

end KPZHorizon

end
