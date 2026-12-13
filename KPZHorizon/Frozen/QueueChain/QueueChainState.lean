module

public import PathLaws.Frozen.KH.Queues.PinnedPath
public import KPZHorizon.Frozen.StateSpace.XSpacePositive
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

abbrev QueueChainState (n : ℕ) := {η : Fin n → PinnedPath // η ∈ xSpacePositive n}

end KPZHorizon

end
