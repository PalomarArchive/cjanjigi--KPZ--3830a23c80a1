-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.Horizon.IsRationalHorizonLaw
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Order.Cadlag
public import PathLaws.Frozen.KH.Queues.PositiveTemperature
import KPZHorizon.HorizonExistenceAux

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology PathLaws.Queues
universe u

namespace KPZHorizon

theorem rational_horizon_law_exists_unique (β : PositiveTemperature) :
    ∃! Q : ProbabilityMeasure (ℚ → C(ℝ, ℝ)), is_rational_horizon_law β Q :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.rational_horizon_law_exists_unique_provider β
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
