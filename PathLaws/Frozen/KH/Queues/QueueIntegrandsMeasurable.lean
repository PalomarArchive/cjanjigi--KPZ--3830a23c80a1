-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.QueueKernel
public import PathLaws.Frozen.KH.Queues.QueueWeight
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
import PathLaws.Queues.Basic

@[expose] public section

open MeasureTheory

namespace PathLaws.Queues

theorem queue_integrands_measurable (β : PositiveTemperature) (B Y : PinnedPath) :
    (∀ y : ℝ, Measurable (queueKernel β B Y y)) ∧ Measurable (queueWeight β B Y) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Queues.queue_integrands_measurable_provider β B Y
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Queues

end
-- FROZEN_ANCHOR_SUFFIX_END
