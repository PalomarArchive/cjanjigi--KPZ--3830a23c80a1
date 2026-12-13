-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.QueuesFutureWorkload.QueueFutureDomain
public import PathLaws.Frozen.KH.QueuesFutureWorkload.FutureWorkloadKernel
public import PathLaws.Frozen.KH.Queues.Q
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import PathLaws.KH.Provider.QueuesFutureWorkload.QFutureIntegral

@[expose] public section

open MeasureTheory Filter

namespace PathLaws.Queues

theorem q_future_integral (β : PositiveTemperature) (p : QueueInput β)
    (hfuture : queue_future_domain β p) :
    ∀ t : ℝ,
      IntegrableOn (futureWorkloadKernel β p t) (Set.Ici t) ∧
      Real.exp (β.1 * q β p t) = ∫ u in Set.Ici t, futureWorkloadKernel β p t u :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Queues.q_future_integral_provider β p hfuture
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Queues

end
-- FROZEN_ANCHOR_SUFFIX_END
