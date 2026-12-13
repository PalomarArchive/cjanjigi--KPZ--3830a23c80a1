module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import KPZHorizon.Frozen.FiniteLaw.OrderedDrifts

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

noncomputable def unitTemperatureDrifts (β : PositiveTemperature) {n : ℕ}
    (lam : OrderedDrifts n) : OrderedDrifts n :=
  ⟨fun i => lam.1 i / β.1, fun _ _ hij => div_lt_div_of_pos_right (lam.2 hij) β.2⟩

end KPZHorizon

end
