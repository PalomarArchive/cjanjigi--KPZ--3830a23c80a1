module

public import PathLaws.Frozen.KH.Queues.PinnedPath
public import KPZHorizon.Frozen.StateSpace.YSpace
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

def ySpaceAbove (n : ℕ) (a : ℝ) : Set (Fin n → PinnedPath) := ySpace n (Set.Ioi a)

end KPZHorizon

end
