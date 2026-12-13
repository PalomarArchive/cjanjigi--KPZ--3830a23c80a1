-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.FiniteLaw.OrderedDrifts
public import KPZHorizon.Frozen.Horizon.HorizonDriftIncrements
public import KPZHorizon.Frozen.Horizon.HorizonPath
public import KPZHorizon.Frozen.Horizon.IsKpzHorizonLaw
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Order.Cadlag
public import PathLaws.Frozen.KH.Cadlag.CoordinateMeasurableSpace
public import PathLaws.Frozen.KH.Queues.PositiveTemperature
import KPZHorizon.Horizon

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology PathLaws.Queues
universe u

namespace KPZHorizon

theorem horizon_drift_increment_stationarity (β : PositiveTemperature) (n : ℕ)
    (lam : OrderedDrifts (n + 1)) (lstar : ℝ)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ) :
    IdentDistrib (horizonDriftIncrements lam.1)
      (horizonDriftIncrements (fun i => lam.1 i + lstar))
      μ μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.horizon_drift_increment_stationarity_provider β n lam lstar μ hμ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
