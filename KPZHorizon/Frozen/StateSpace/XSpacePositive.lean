module

public import PathLaws.Frozen.KH.Queues.PinnedPath
public import KPZHorizon.Frozen.StateSpace.XSpace
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

def xSpacePositive (n : ℕ) : Set (Fin n → PinnedPath) := xSpace n (Set.Ioi 0)

end KPZHorizon

end
