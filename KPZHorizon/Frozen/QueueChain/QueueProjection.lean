-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.HasLeftSlope
public import KPZHorizon.Frozen.StateSpace.YSpaceAbove
public import KPZHorizon.Frozen.StateSpace.IsScriptD
public import KPZHorizon.Frozen.Multiline.IsMultilineUpdate
public import KPZHorizon.Frozen.QueueChain.IsQueueUpdate
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import KPZHorizon.QueueChain

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

theorem queue_projection (β : PositiveTemperature) {n : ℕ} (a : ℝ)
    (B : PinnedPath) (Y η Ybar : Fin n → PinnedPath) (C : Fin (n + 1) → PinnedPath)
    (hB : has_left_slope B a) (hY : Y ∈ ySpaceAbove n a)
    (hη : is_script_d β Y η) (hupdate : is_multiline_update β B Y C Ybar)
    (ζ : Fin n → PinnedPath) :
    is_queue_update β B η ζ ↔ is_script_d β Ybar ζ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.queue_projection_provider β a B Y η Ybar C hB hY hη hupdate ζ
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end

-- FROZEN_ANCHOR_SUFFIX_END
