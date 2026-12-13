-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import KPZHorizon.Frozen.StateSpace.YSpace
public import KPZHorizon.Frozen.StateSpace.XSpace
public import KPZHorizon.Frozen.StateSpace.IsScriptD
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
import KPZHorizon.StateSpace

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

theorem script_d_mem_xSpace (β : PositiveTemperature) (n : ℕ) (A : Set ℝ)
    (Y η : Fin n → PinnedPath) (hY : Y ∈ ySpace n A) (hη : is_script_d β Y η) :
    η ∈ xSpace n A :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.script_d_mem_xSpace_provider β n A Y η hY hη
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
