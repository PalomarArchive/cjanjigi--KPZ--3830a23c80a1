-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import KPZHorizon.Frozen.StateSpace.YSpaceReal
public import KPZHorizon.Frozen.StateSpace.IsScriptD
public import KPZHorizon.Frozen.Consistency.DeleteCoordinate
public import KPZHorizon.Frozen.Consistency.IsDeletionUpdate
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import KPZHorizon.Consistency

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

theorem script_d_delete_coordinate (β : PositiveTemperature) {n : ℕ}
    (i : Fin (n + 1)) (Y η : Fin (n + 1) → PinnedPath) (Z : Fin n → PinnedPath)
    (hY : Y ∈ ySpaceReal (n + 1)) (hη : is_script_d β Y η)
    (hZ : is_deletion_update β i Y Z) :
    is_script_d β Z (deleteCoordinate i η) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.script_d_delete_coordinate_provider β i Y η Z hY hη hZ
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end

-- FROZEN_ANCHOR_SUFFIX_END
