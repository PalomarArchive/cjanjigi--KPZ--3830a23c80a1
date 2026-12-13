module

public import KPZHorizon.HorizonJumps.EdgeLimits

@[expose] public section

namespace KPZHorizon

/-- H `thm:jumps_every_edge`, KH-E5: rational edges determine all real edge jumps. -/
theorem horizon_rational_jumps_iff_provider (F : HorizonPath) (hF : F ∈ horizon_full_event) :
    F ∈ horizonRationalJumpEvent ↔ F ∈ horizonJumpEvent :=
  horizon_rational_jumps_iff_impl F hF

end KPZHorizon
