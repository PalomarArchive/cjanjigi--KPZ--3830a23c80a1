module

public import PathLaws.Frozen.KH.Queues.PinnedPath
public import KPZHorizon.Frozen.StateSpace.ASpace
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

def aSpacePositive (n : ℕ) : Set (Fin n → PinnedPath) := aSpace n (Set.Ioi 0)

end KPZHorizon

end
