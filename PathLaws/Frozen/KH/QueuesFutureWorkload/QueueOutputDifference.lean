module

public import PathLaws.Frozen.KH.Queues.D
public import PathLaws.Frozen.KH.Queues.R

@[expose] public section

namespace PathLaws.Queues

noncomputable def queueOutputDifference (β : PositiveTemperature) (p : QueueInput β)
    (t : ℝ) : ℝ :=
  d β p t - r β p t

end PathLaws.Queues

end
