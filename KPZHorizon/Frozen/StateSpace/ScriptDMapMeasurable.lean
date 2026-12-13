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

open MeasureTheory PathLaws.Queues

namespace KPZHorizon

theorem script_d_map_measurable (β : PositiveTemperature) (n : ℕ) (A : Set ℝ)
    (hA : MeasurableSet A) :
    ∃ F : {Y : Fin n → PinnedPath // Y ∈ ySpace n A} →
        {η : Fin n → PinnedPath // η ∈ xSpace n A},
      (∀ Y, is_script_d β Y.1 (F Y).1) ∧ Measurable F :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.script_d_map_measurable_provider β n A hA
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
