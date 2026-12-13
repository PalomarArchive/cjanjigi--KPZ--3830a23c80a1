module

public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

def deleteCoordinate {n : ℕ} (i : Fin (n + 1))
    (η : Fin (n + 1) → PinnedPath) : Fin n → PinnedPath := η ∘ i.succAbove

end KPZHorizon

end
