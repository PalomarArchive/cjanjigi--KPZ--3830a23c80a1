-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.IsDIterate
public import PathLaws.Frozen.KH.QueueScaling.ReanchorPinned
public import PathLaws.Frozen.KH.QueueScaling.ReanchorPaths
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import PathLaws.Queues.Scaling

@[expose] public section

namespace PathLaws.Queues

theorem is_d_iterate_reanchor (β : PositiveTemperature) (a : ℝ) (n : ℕ)
    (Y : Fin (n + 1) → PinnedPath) (η : PinnedPath) (hη : is_d_iterate β n Y η) :
    is_d_iterate β n (reanchorPaths a Y) (reanchorPinned a η) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Queues.is_d_iterate_reanchor_provider β a n Y η hη
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Queues

end

-- FROZEN_ANCHOR_SUFFIX_END
