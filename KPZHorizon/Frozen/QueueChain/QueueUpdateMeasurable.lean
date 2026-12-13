-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import KPZHorizon.Frozen.QueueChain.ZeroSlopeDriver
public import KPZHorizon.Frozen.QueueChain.QueueChainState
public import KPZHorizon.Frozen.QueueChain.IsQueueUpdate
public import KPZHorizon.QueueChain

@[expose] public section

open MeasureTheory PathLaws.Queues

namespace KPZHorizon

theorem queue_update_measurable (β : PositiveTemperature) (n : ℕ) :
    ∃ T : ZeroSlopeDriver × QueueChainState n → QueueChainState n,
      Measurable T ∧ ∀ p, is_queue_update β p.1.1 p.2.1 (T p).1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.queue_update_measurable_provider β n
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end

-- FROZEN_ANCHOR_SUFFIX_END
