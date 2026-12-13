-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import KPZHorizon.Frozen.StateSpace.IsScriptD
public import PathLaws.Frozen.KH.QueueScaling.TemperatureProduct
public import PathLaws.Frozen.KH.QueueScaling.TTransformPaths
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import KPZHorizon.FiniteLaw

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

theorem is_script_d_tTransform (β γ : PositiveTemperature) (α : ℝ) {n : ℕ}
    (Y η : Fin n → PinnedPath) (hη : is_script_d β Y η) :
    is_script_d (temperatureProduct β γ) (tTransformPaths γ α Y)
      (tTransformPaths γ α η) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.is_script_d_tTransform_provider β γ α Y η hη
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end

-- FROZEN_ANCHOR_SUFFIX_END
