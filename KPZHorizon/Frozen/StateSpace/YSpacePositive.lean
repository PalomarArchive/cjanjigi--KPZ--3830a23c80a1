module

public import PathLaws.Frozen.KH.Queues.PinnedPath
public import KPZHorizon.Frozen.StateSpace.YSpace
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

def ySpacePositive (n : ℕ) : Set (Fin n → PinnedPath) := ySpace n (Set.Ioi 0)

end KPZHorizon

end
