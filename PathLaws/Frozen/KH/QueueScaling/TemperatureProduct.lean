module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature

@[expose] public section

namespace PathLaws.Queues

def temperatureProduct (β γ : PositiveTemperature) : PositiveTemperature :=
  ⟨β.1 * γ.1, mul_pos β.2 γ.2⟩

end PathLaws.Queues

end
