module

public import PathLaws.Frozen.KH.Queues.QueueInput
public import PathLaws.Frozen.KH.QueueScaling.UnitTemperature
public import PathLaws.Frozen.KH.Intertwining.LowerTriangleIntegrable

@[expose] public section

namespace PathLaws.Queues

abbrev LowerTriangleInput :=
  {p : QueueInput unitTemperature × QueueInput unitTemperature //
    p.1.1.2 = p.2.1.1 ∧ lower_triangle_integrable p.1 p.2}

end PathLaws.Queues

end
