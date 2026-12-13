module

public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import Mathlib.Order.Fin.Basic

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

def pathSubvector {n k : ℕ} (ι : Fin k ↪o Fin n)
    (η : Fin n → PinnedPath) : Fin k → PinnedPath := η ∘ ι

end KPZHorizon

end
