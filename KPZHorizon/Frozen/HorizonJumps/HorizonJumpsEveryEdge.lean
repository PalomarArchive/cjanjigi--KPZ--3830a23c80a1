-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.Horizon.IsKpzHorizonLaw
public import KPZHorizon.Frozen.HorizonJumps.HorizonJumpEvent
import KPZHorizon.Provider.HorizonJumps.HorizonJumpsEveryEdge

@[expose] public section

open MeasureTheory

namespace KPZHorizon

theorem horizon_jumps_every_edge (β : PathLaws.Queues.PositiveTemperature)
    (P : Measure HorizonPath) (hP : is_kpz_horizon_law β P) :
    ∃ E : Set HorizonPath, MeasurableSet E ∧ P E = 1 ∧
      ∀ F ∈ E, F ∈ horizonJumpEvent :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by sorry
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
