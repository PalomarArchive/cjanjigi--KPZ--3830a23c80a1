-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.Q
public import PathLaws.Frozen.KH.Queues.IsDIterate
public import KPZHorizon.Frozen.Consistency.JoinQueuePaths
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import KPZHorizon.Consistency

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

theorem queue_iter (β : PositiveTemperature) (p q : ℕ)
    (U : Fin p → PinnedPath) (V : Fin (q + 1) → PinnedPath)
    (P η : PinnedPath) (hP : is_d_iterate β q V P) :
    is_d_iterate β (p + q) (joinQueuePaths U V) η ↔
      is_d_iterate β p (Fin.snoc U P) η :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.queue_iter_provider β p q U V P η hP
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end

-- FROZEN_ANCHOR_SUFFIX_END
