module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.IsR
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun

@[expose] public section

namespace PathLaws.Queues

def is_residual_chain (β : PositiveTemperature) {n : ℕ}
    (B Y : Fin n → PinnedPath) : Prop :=
  ∀ i j : Fin n, i.1 + 1 = j.1 → is_r β (B i) (Y i) (B j)

end PathLaws.Queues

end
