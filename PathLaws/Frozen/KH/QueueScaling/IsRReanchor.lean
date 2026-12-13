-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.IsR
public import PathLaws.Frozen.KH.QueueScaling.ReanchorPinned
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import PathLaws.Queues.Scaling

@[expose] public section

namespace PathLaws.Queues

theorem is_r_reanchor (β : PositiveTemperature) (a : ℝ) (B Y R : PinnedPath)
    (hR : is_r β B Y R) :
    is_r β (reanchorPinned a B) (reanchorPinned a Y) (reanchorPinned a R) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Queues.is_r_reanchor_provider β a B Y R hR
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Queues

end

-- FROZEN_ANCHOR_SUFFIX_END
