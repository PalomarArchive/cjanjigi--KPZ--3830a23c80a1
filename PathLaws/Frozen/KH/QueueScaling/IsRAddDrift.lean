-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.IsR
public import PathLaws.Frozen.KH.QueueScaling.AddDriftPinned
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import PathLaws.Queues.Scaling

@[expose] public section

namespace PathLaws.Queues

theorem is_r_addDrift (β : PositiveTemperature) (α : ℝ) (B Y R : PinnedPath)
    (hR : is_r β B Y R) :
    is_r β (addDriftPinned α B) (addDriftPinned α Y) (addDriftPinned α R) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Queues.is_r_addDrift_provider β α B Y R hR
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Queues

end

-- FROZEN_ANCHOR_SUFFIX_END
