-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.Horizon.HorizonPath
public import KPZHorizon.Frozen.Horizon.HorizonReanchorFamily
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

theorem horizon_translation_invariance (β : PositiveTemperature) (a : ℝ)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ) :
    IdentDistrib (horizonReanchorFamily a) (fun F : HorizonPath => F.1)
      μ μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.horizon_translation_invariance_provider β a μ hμ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
