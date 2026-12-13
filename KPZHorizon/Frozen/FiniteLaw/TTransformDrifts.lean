module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import KPZHorizon.Frozen.FiniteLaw.OrderedDrifts

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

noncomputable def tTransformDrifts (γ : PositiveTemperature) (α : ℝ) {n : ℕ}
    (lam : OrderedDrifts n) : OrderedDrifts n :=
  ⟨fun i => γ.1 * lam.1 i + α, fun _ _ hij =>
    add_lt_add_left (mul_lt_mul_of_pos_left (lam.2 hij) γ.2) α⟩

end KPZHorizon

end
