-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.Q
public import KPZHorizon.Frozen.StateSpace.YSpaceReal
public import KPZHorizon.Frozen.StateSpace.IsScriptD
public import KPZHorizon.Frozen.Multiline.IsMultilineUpdate
public import KPZHorizon.Frozen.Consistency.DeleteCoordinate
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import KPZHorizon.Consistency

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

theorem queue_iter_2 (β : PositiveTemperature) (q : ℕ)
    (B : PinnedPath) (V Vhat : Fin (q + 1) → PinnedPath)
    (C η : Fin (q + 2) → PinnedPath)
    (hY : Fin.cons B V ∈ ySpaceReal (q + 2))
    (hη : is_script_d β (Fin.cons B V) η)
    (hupdate : is_multiline_update β B V C Vhat) :
    is_script_d β Vhat (deleteCoordinate 0 η) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.queue_iter_2_provider β q B V Vhat C η hY hη hupdate
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end

-- FROZEN_ANCHOR_SUFFIX_END
