-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.QueueDomainCondition
public import PathLaws.Frozen.KH.QueueScaling.TTransformPinned
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import PathLaws.Queues.Scaling

@[expose] public section

namespace PathLaws.Queues

theorem queue_domain_tTransform (γ : PositiveTemperature) (α : ℝ) (B Y : PinnedPath) :
    queue_domain (tTransformPinned γ α B) (tTransformPinned γ α Y) ↔
      queue_domain B Y :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Queues.queue_domain_tTransform_provider γ α B Y
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Queues

end

-- FROZEN_ANCHOR_SUFFIX_END
