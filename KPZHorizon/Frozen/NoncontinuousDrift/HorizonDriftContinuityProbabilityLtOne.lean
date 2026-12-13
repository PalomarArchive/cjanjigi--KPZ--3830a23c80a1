-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.NoncontinuousDrift.HorizonDriftContinuityEvent
public import KPZHorizon.Frozen.Horizon.IsKpzHorizonLaw
import KPZHorizon.Provider.NoncontinuousDrift.HorizonDriftContinuityProbabilityLtOne

@[expose] public section

open MeasureTheory PathLaws.Queues

namespace KPZHorizon

theorem horizon_drift_continuity_probability_lt_one
    (y : ℝ) (hy : y ≠ 0) (β : PositiveTemperature)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ) :
    μ (horizonDriftContinuityEvent y) < 1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.horizon_drift_continuity_probability_lt_one_provider y hy β μ hμ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
