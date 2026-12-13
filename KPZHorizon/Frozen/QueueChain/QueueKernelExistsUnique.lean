-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import KPZHorizon.Frozen.QueueChain.QueueChainState
public import KPZHorizon.Frozen.QueueChain.IsQueueKernel
public import KPZHorizon.QueueChain

@[expose] public section

open ProbabilityTheory PathLaws.Queues

namespace KPZHorizon

theorem queue_kernel_exists_unique (β : PositiveTemperature) (n : ℕ) :
    ∃! κ : Kernel (QueueChainState n) (QueueChainState n),
      is_queue_kernel β n κ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.queue_kernel_exists_unique_provider β n
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end

-- FROZEN_ANCHOR_SUFFIX_END
