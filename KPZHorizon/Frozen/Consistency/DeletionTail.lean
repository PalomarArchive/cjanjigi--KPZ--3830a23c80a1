module

public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

def deletionTail {n : ℕ} (i : Fin (n + 1)) (Y : Fin (n + 1) → PinnedPath) :
    Fin (n - i.1) → PinnedPath :=
  fun j => Y ⟨i.1 + 1 + j.1, by omega⟩

end KPZHorizon

end
