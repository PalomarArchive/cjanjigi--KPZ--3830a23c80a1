module

public import PathLaws.Frozen.KH.Queues.QueueWeightIntegral

@[expose] public section

open MeasureTheory Filter

namespace PathLaws.Queues

def queue_future_domain (β : PositiveTemperature) (p : QueueInput β) : Prop :=
  Tendsto (queueWeightIntegral β p) atTop atTop

end PathLaws.Queues

end
