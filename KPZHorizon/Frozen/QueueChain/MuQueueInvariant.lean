-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import KPZHorizon.Frozen.FiniteLaw.OrderedDrifts
public import KPZHorizon.Frozen.FiniteLaw.IsMu
public import KPZHorizon.Frozen.QueueChain.QueueChainState
public import KPZHorizon.Frozen.QueueChain.IsQueueKernel
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import Mathlib.Probability.Kernel.Invariance
import KPZHorizon.QueueChainInvariant

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws.Queues

namespace KPZHorizon

theorem mu_queue_invariant (β : PositiveTemperature) {n : ℕ}
    (lam : OrderedDrifts n) (hlampos : ∀ i, 0 < lam.1 i)
    (μ : Measure (Fin n → PinnedPath)) (hμ : is_mu β lam μ)
    (κ : Kernel (QueueChainState n) (QueueChainState n)) (hκ : is_queue_kernel β n κ) :
    ∃ μX : Measure (QueueChainState n), IsProbabilityMeasure μX ∧
      Measure.map Subtype.val μX = μ ∧ Kernel.Invariant κ μX :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.mu_queue_invariant_provider β lam hlampos μ hμ κ hκ
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end

-- FROZEN_ANCHOR_SUFFIX_END
