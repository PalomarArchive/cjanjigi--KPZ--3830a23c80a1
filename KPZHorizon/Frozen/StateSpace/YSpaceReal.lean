module

public import PathLaws.Frozen.KH.Queues.PinnedPath
public import KPZHorizon.Frozen.StateSpace.YSpace
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

def ySpaceReal (n : ℕ) : Set (Fin n → PinnedPath) := ySpace n Set.univ

end KPZHorizon

end
