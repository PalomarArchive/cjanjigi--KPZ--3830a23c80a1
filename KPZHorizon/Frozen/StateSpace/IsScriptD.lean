module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.IsDIterate
public import PathLaws.Frozen.KH.Queues.PathPrefix
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

def is_script_d (β : PositiveTemperature) {n : ℕ}
    (Y η : Fin n → PinnedPath) : Prop :=
  ∀ i : Fin n, is_d_iterate β i.1 (pathPrefix Y i) (η i)

end KPZHorizon

end
