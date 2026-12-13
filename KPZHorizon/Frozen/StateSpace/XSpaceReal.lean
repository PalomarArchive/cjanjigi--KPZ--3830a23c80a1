module

public import PathLaws.Frozen.KH.Queues.PinnedPath
public import KPZHorizon.Frozen.StateSpace.XSpace
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

def xSpaceReal (n : ℕ) : Set (Fin n → PinnedPath) := xSpace n Set.univ

end KPZHorizon

end
