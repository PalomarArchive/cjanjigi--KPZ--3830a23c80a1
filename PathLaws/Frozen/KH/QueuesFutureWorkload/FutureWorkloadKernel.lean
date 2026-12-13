module

public import PathLaws.Frozen.KH.QueuesFutureWorkload.QueueOutputDifference

@[expose] public section

namespace PathLaws.Queues

noncomputable def futureWorkloadKernel (β : PositiveTemperature) (p : QueueInput β)
    (t u : ℝ) : ℝ :=
  Real.exp (-β.1 * (queueOutputDifference β p u - queueOutputDifference β p t))

end PathLaws.Queues

end
