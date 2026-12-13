-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.Horizon.HorizonPath
public import KPZHorizon.Frozen.Horizon.HorizonReindexedFamily
public import KPZHorizon.Frozen.Horizon.HorizonScaledFamily
public import KPZHorizon.Frozen.Horizon.IsKpzHorizonLaw
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Order.Cadlag
public import PathLaws.Frozen.KH.Cadlag.CoordinateMeasurableSpace
public import PathLaws.Frozen.KH.QueueScaling.TemperatureProduct
public import PathLaws.Frozen.KH.Queues.PositiveTemperature
import KPZHorizon.Horizon

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology PathLaws.Queues
universe u

namespace KPZHorizon

theorem horizon_scaling_invariance (β γ : PositiveTemperature) (α : ℝ)
    (μ ν : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ)
    (hν : is_kpz_horizon_law (temperatureProduct β γ) ν) :
    IdentDistrib (horizonScaledFamily γ α) (horizonReindexedFamily γ α)
      μ ν :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.horizon_scaling_invariance_provider β γ α μ ν hμ hν
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
