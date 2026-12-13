module

public import KPZHorizon.Frozen.Horizon.HorizonPath
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Order.Cadlag
public import PathLaws.Frozen.KH.Cadlag.CoordinateMeasurableSpace
public import PathLaws.Frozen.KH.Queues.PositiveTemperature

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology PathLaws.Queues
universe u

namespace KPZHorizon

def horizonReindexedFamily (γ : PositiveTemperature) (α : ℝ)
    (F : HorizonPath) : ℝ → C(ℝ, ℝ) :=
  fun l => F.1 (γ.1 * l + α)

end KPZHorizon

end
