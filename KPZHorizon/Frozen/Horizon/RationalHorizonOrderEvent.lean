module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Order.Cadlag
public import PathLaws.Frozen.KH.Queues.IncrementLt
public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.Q

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology PathLaws.Queues
universe u

namespace KPZHorizon

def rational_horizon_order_event : Set (ℚ → C(ℝ, ℝ)) :=
  {f | ∀ p q : ℚ, p < q → increment_lt (f p) (f q)}

end KPZHorizon

end
