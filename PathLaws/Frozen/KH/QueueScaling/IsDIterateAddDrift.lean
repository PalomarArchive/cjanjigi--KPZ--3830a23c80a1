-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.IsDIterate
public import PathLaws.Frozen.KH.QueueScaling.AddDriftPinned
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import PathLaws.Queues.Scaling

@[expose] public section

namespace PathLaws.Queues

theorem is_d_iterate_addDrift (β : PositiveTemperature) (α : ℝ) (n : ℕ)
    (Y : Fin (n + 1) → PinnedPath) (η : PinnedPath) (hη : is_d_iterate β n Y η) :
    is_d_iterate β n (fun i => addDriftPinned α (Y i)) (addDriftPinned α η) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Queues.is_d_iterate_addDrift_provider β α n Y η hη
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Queues

end

-- FROZEN_ANCHOR_SUFFIX_END
