module

public import PathLaws.Frozen.KH.Queues.QueueInput
public import PathLaws.Frozen.KH.QueueScaling.UnitTemperature
public import PathLaws.Frozen.KH.Intertwining.LowerTriangleWeight

@[expose] public section

open MeasureTheory

namespace PathLaws.Queues

def lower_triangle_integrable (p₁ p₂ : QueueInput unitTemperature) : Prop :=
  ∀ x : ℝ, IntegrableOn (lowerTriangleWeight p₁ p₂) (Set.Iic x)

end PathLaws.Queues

end
