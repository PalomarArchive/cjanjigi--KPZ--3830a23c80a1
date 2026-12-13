module

public import KPZHorizon.Frozen.Horizon.HorizonPath
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Order.Cadlag
public import PathLaws.Frozen.KH.Cadlag.CoordinateMeasurableSpace
public import PathLaws.Frozen.KH.Cadlag.PinnedProfiles
public import PathLaws.Frozen.KH.Queues.IncrementLt
public import PathLaws.Frozen.KH.Queues.PositiveTemperature

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology PathLaws.Queues
universe u

namespace KPZHorizon

def horizon_full_event : Set HorizonPath :=
  {F | PathLaws.Cadlag.pinned_profiles F.1 ∧
    ∀ l₁ l₂ : ℝ, l₁ < l₂ → increment_lt (F.1 l₁) (F.1 l₂)}

end KPZHorizon

end
