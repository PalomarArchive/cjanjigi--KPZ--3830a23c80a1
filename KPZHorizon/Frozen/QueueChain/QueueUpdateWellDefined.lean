-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import KPZHorizon.Frozen.StateSpace.XSpacePositive
public import KPZHorizon.Frozen.QueueChain.ZeroSlopeDriver
public import KPZHorizon.Frozen.QueueChain.QueueChainState
public import KPZHorizon.Frozen.QueueChain.IsQueueUpdate
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import KPZHorizon.QueueChain

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

theorem queue_update_well_defined (β : PositiveTemperature) (n : ℕ)
    (B : ZeroSlopeDriver) (η : QueueChainState n) :
    (∃! ζ : Fin n → PinnedPath, is_queue_update β B.1 η.1 ζ) ∧
      ∀ ζ : Fin n → PinnedPath, is_queue_update β B.1 η.1 ζ →
        ζ ∈ xSpacePositive n :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.queue_update_well_defined_provider β n B η
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end

-- FROZEN_ANCHOR_SUFFIX_END
