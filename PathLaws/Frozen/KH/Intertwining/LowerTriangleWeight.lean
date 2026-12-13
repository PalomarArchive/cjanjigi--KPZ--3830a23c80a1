module

public import PathLaws.Frozen.KH.Queues.QueueWeight
public import PathLaws.Frozen.KH.Queues.QueueInput
public import PathLaws.Frozen.KH.Queues.QueueWeightIntegral
public import PathLaws.Frozen.KH.QueueScaling.UnitTemperature

@[expose] public section

namespace PathLaws.Queues

noncomputable def lowerTriangleWeight
    (p₁ p₂ : QueueInput unitTemperature) (x : ℝ) : ℝ :=
  queueWeight unitTemperature p₂.1.1 p₂.1.2 x *
    queueWeightIntegral unitTemperature p₁ x

end PathLaws.Queues

end
