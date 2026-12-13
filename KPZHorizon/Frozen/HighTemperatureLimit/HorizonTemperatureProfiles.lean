module

public import KPZHorizon.Frozen.FiniteLaw.OrderedDrifts
public import KPZHorizon.Frozen.Horizon.HorizonPath
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Order.Cadlag
public import PathLaws.Frozen.KH.BrownianTools.LinearDriftPath
public import PathLaws.Frozen.KH.Cadlag.CoordinateMeasurableSpace
public import PathLaws.Frozen.KH.Cadlag.ProfileProjection

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology PathLaws.Queues

namespace KPZHorizon

noncomputable def horizonTemperatureProfiles {k : ℕ} (lam : OrderedDrifts k)
    (F : HorizonPath) : C(ℝ, Fin k → ℝ) :=
  (PathLaws.Cadlag.profileProjection lam.1 F).comp (PathLaws.linearDriftPath 2)

end KPZHorizon

end
