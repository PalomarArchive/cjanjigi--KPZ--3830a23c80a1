module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.IsD
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

def is_queue_update (β : PositiveTemperature) {n : ℕ}
    (B : PinnedPath) (η ζ : Fin n → PinnedPath) : Prop :=
  ∀ i : Fin n, is_d β B (η i) (ζ i)

end KPZHorizon

end
