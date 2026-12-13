module

public import PathLaws.Frozen.KH.Queues.QueueWeight
public import PathLaws.Frozen.KH.Queues.QueueWeightIntegral
public import PathLaws.Frozen.KH.QueueScaling.UnitTemperature
public import PathLaws.Frozen.KH.Intertwining.LowerTriangleInput
public import PathLaws.Frozen.KH.Intertwining.IntertwiningU

@[expose] public section

namespace PathLaws.Queues

noncomputable def intertwiningIPrimeWeight (p : LowerTriangleInput) (x : ℝ) : ℝ :=
  queueWeight unitTemperature p.1.1.1.1 p.1.1.1.2 x * intertwiningU p x /
    (queueWeightIntegral unitTemperature p.1.1 x) ^ 2

end PathLaws.Queues

end
