module

public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

namespace PathLaws.Queues

def pathTail {n : ℕ} (Y : Fin n → PinnedPath) (k : Fin n) :
    Fin (n - k.1) → PinnedPath :=
  fun i => Y ⟨k.1 + i.1, by omega⟩

end PathLaws.Queues

end
