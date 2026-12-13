-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.Horizon.HorizonFullEvent
public import KPZHorizon.Frozen.Horizon.HorizonPath
public import KPZHorizon.Frozen.Horizon.IsKpzHorizonLaw
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Order.Cadlag
public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import PathLaws.Frozen.KH.Cadlag.CoordinateMeasurableSpace
public import PathLaws.Frozen.KH.Cadlag.Eval
public import PathLaws.Frozen.KH.Queues.PositiveTemperature
import KPZHorizon.Horizon

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology PathLaws.Queues
universe u

namespace KPZHorizon

theorem kpz_horizon_law_characterization (β : PositiveTemperature)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ) :
    is_kpz_horizon_law β μ ∧
      (∀ l : ℝ, PathLaws.is_two_sided_brownian_with_drift
        (PathLaws.Cadlag.eval l) μ 1 l) ∧
      MeasurableSet horizon_full_event ∧
      μ horizon_full_event = 1 ∧
      ∀ P : ProbabilityMeasure HorizonPath,
        is_kpz_horizon_law β P ↔ (P : Measure HorizonPath) = μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.kpz_horizon_law_characterization_provider β μ hμ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
