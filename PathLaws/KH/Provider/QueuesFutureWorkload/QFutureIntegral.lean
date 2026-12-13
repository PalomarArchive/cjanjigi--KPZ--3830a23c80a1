module

public import PathLaws.Queues.FutureWorkload

@[expose] public section

/-!
Provider for the future workload identity in H, `thm:ocy`, KH-E57.
-/

open MeasureTheory Filter

namespace PathLaws.Queues

/-- H, `thm:ocy`, KH-E57: the exponential workload is the integral of
the future output-increment kernel, which is integrable. -/
theorem q_future_integral_provider (β : PositiveTemperature) (p : QueueInput β)
    (hfuture : queue_future_domain β p) :
    ∀ t : ℝ,
      IntegrableOn (futureWorkloadKernel β p t) (Set.Ici t) ∧
      Real.exp (β.1 * q β p t) = ∫ u in Set.Ici t, futureWorkloadKernel β p t u :=
  FutureWorkload.integrable_representation β p hfuture

end PathLaws.Queues
