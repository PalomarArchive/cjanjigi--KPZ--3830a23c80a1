module

public import KPZHorizon.Frozen.Horizon.HorizonLeftProfile
public import KPZHorizon.Frozen.Horizon.HorizonPath
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Order.Cadlag
public import PathLaws.Frozen.KH.Cadlag.CoordinateMeasurableSpace
public import PathLaws.Frozen.KH.Cadlag.MonotoneRationalProfiles
public import PathLaws.Frozen.KH.Cadlag.RationalAbove
public import PathLaws.Frozen.KH.Cadlag.RationalBelow
public import PathLaws.Frozen.KH.Queues.PositiveTemperature

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology PathLaws.Queues
universe u

namespace KPZHorizon

def is_rational_horizon_extension (f : PathLaws.Cadlag.MonotoneRationalProfiles)
    (F : HorizonPath) : Prop :=
  ∀ l : ℝ,
    Tendsto f.1 (PathLaws.Cadlag.rationalAbove l) (𝓝 (F.1 l)) ∧
      Tendsto f.1 (PathLaws.Cadlag.rationalBelow l) (𝓝 (horizonLeftProfile F l))

end KPZHorizon

end
