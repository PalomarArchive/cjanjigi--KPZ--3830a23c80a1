-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import KPZHorizon.Frozen.StateSpace.YSpace
public import KPZHorizon.Frozen.StateSpace.IsScriptD
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
import KPZHorizon.StateSpace

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

theorem script_d_exists_unique (β : PositiveTemperature) (n : ℕ) (A : Set ℝ)
    (Y : Fin n → PinnedPath) (hY : Y ∈ ySpace n A) :
    ∃! η : Fin n → PinnedPath, is_script_d β Y η :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.script_d_exists_unique_provider β n A Y hY
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
