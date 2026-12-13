-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.Horizon.IsRationalHorizonLaw
public import KPZHorizon.Frozen.Horizon.RationalHorizonDomain
public import KPZHorizon.Frozen.Horizon.RationalHorizonOrderEvent
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Order.Cadlag
public import PathLaws.Frozen.KH.Queues.PositiveTemperature
import KPZHorizon.Horizon

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology PathLaws.Queues
universe u

namespace KPZHorizon

theorem rational_horizon_full_domain (β : PositiveTemperature)
    (Q : ProbabilityMeasure (ℚ → C(ℝ, ℝ))) (hQ : is_rational_horizon_law β Q) :
    MeasurableSet rational_horizon_domain ∧
      (Q : Measure (ℚ → C(ℝ, ℝ))) rational_horizon_domain = 1 ∧
      ∀ᵐ f ∂(Q : Measure (ℚ → C(ℝ, ℝ))),
        f ∈ rational_horizon_order_event :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.rational_horizon_full_domain_provider β Q hQ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
