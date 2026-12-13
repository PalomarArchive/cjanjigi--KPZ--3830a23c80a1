module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Order.Cadlag
public import PathLaws.Frozen.KH.Cadlag.MonotoneIncrements
public import PathLaws.Frozen.KH.Cadlag.PinnedProfiles
public import PathLaws.Frozen.KH.Queues.PositiveTemperature

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology PathLaws.Queues
universe u

namespace KPZHorizon

def rational_horizon_domain : Set (ℚ → C(ℝ, ℝ)) :=
  {f | PathLaws.Cadlag.pinned_profiles f ∧ PathLaws.Cadlag.monotone_increments f}

end KPZHorizon

end
