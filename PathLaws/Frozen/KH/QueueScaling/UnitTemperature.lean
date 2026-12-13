module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature

@[expose] public section

namespace PathLaws.Queues

def unitTemperature : PositiveTemperature := ⟨1, zero_lt_one⟩

end PathLaws.Queues

end
