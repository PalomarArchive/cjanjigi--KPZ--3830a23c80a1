-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.IsR
public import PathLaws.Frozen.KH.QueueScaling.TemperatureProduct
public import PathLaws.Frozen.KH.QueueScaling.TTransformPinned
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import PathLaws.Queues.Scaling

@[expose] public section

namespace PathLaws.Queues

theorem is_r_tTransform (β γ : PositiveTemperature) (α : ℝ) (B Y R : PinnedPath)
    (hR : is_r β B Y R) :
    is_r (temperatureProduct β γ) (tTransformPinned γ α B)
      (tTransformPinned γ α Y) (tTransformPinned γ α R) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Queues.is_r_tTransform_provider β γ α B Y R hR
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Queues

end

-- FROZEN_ANCHOR_SUFFIX_END
