-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.HasLeftSlope
public import PathLaws.Frozen.KH.Queues.QueueDomainCondition
public import PathLaws.Frozen.KH.Queues.QueueInput
public import PathLaws.Frozen.KH.Queues.D
public import PathLaws.Frozen.KH.Queues.R
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
import PathLaws.Queues.Basic

@[expose] public section


namespace PathLaws.Queues

theorem queue_preserves_left_slopes (β : PositiveTemperature) (B Y : PinnedPath)
    (a b : ℝ) (hB : has_left_slope B a) (hY : has_left_slope Y b) (hab : a < b) :
    queue_domain B Y ∧ ∃ p : QueueInput β, p.1 = (B, Y) ∧
      has_left_slope (r β p) a ∧ has_left_slope (d β p) b :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Queues.queue_preserves_left_slopes_provider β B Y a b hB hY hab
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Queues

end
-- FROZEN_ANCHOR_SUFFIX_END
