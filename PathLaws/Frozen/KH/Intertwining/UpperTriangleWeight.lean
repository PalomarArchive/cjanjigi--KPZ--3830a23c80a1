module

public import PathLaws.Frozen.KH.Queues.QueueWeight
public import PathLaws.Frozen.KH.Queues.QueueInput
public import PathLaws.Frozen.KH.Queues.QueueWeightIntegral
public import PathLaws.Frozen.KH.QueueScaling.UnitTemperature

@[expose] public section

namespace PathLaws.Queues

noncomputable def upperTriangleWeight
    (p₁ p₂ : QueueInput unitTemperature) (x : ℝ) : ℝ :=
  queueWeight unitTemperature p₁.1.1 p₁.1.2 x *
    queueWeightIntegral unitTemperature p₂ x

end PathLaws.Queues

end
