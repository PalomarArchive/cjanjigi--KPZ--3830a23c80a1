module

public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.Q
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

def joinQueuePaths {p q : ℕ} (U : Fin p → PinnedPath)
    (V : Fin (q + 1) → PinnedPath) : Fin (p + q + 1) → PinnedPath :=
  Fin.append U V ∘ Fin.cast (Nat.add_assoc p q 1)

end KPZHorizon

end
