-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.HasLeftSlope
public import PathLaws.Frozen.KH.Queues.IsD
public import PathLaws.Frozen.KH.Queues.IsDIterate
public import PathLaws.Frozen.KH.Queues.PathPrefix
public import KPZHorizon.Frozen.StateSpace.YSpaceAbove
public import KPZHorizon.Frozen.StateSpace.IsScriptD
public import KPZHorizon.Frozen.Multiline.IsMultilineUpdate
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import KPZHorizon.QueueChain

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

theorem queue_projection_coordinate (β : PositiveTemperature) {n : ℕ} (a : ℝ)
    (B : PinnedPath) (Y η Ybar : Fin n → PinnedPath) (C : Fin (n + 1) → PinnedPath)
    (hB : has_left_slope B a) (hY : Y ∈ ySpaceAbove n a)
    (hη : is_script_d β Y η) (hupdate : is_multiline_update β B Y C Ybar)
    (k : Fin n) (Z : PinnedPath) :
    is_d β B (η k) Z ↔ is_d_iterate β k.1 (pathPrefix Ybar k) Z :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.queue_projection_coordinate_provider β a B Y η Ybar C hB hY hη hupdate k Z
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end

-- FROZEN_ANCHOR_SUFFIX_END
