module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature

public import KPZHorizon.Frozen.FiniteLaw.OrderedDrifts
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Order.Cadlag
public import PathLaws.Frozen.KH.BrownianTools.LinearDriftPath
public import PathLaws.Frozen.KH.WholeLineProducts.BundleProfiles

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology PathLaws.Queues

namespace KPZHorizon

noncomputable def brownianAffineProfiles {k : ℕ} (lam : OrderedDrifts k)
    (B : C(ℝ, ℝ)) : C(ℝ, Fin k → ℝ) :=
  PathLaws.WholeLine.bundleProfiles (fun i =>
    B.comp (PathLaws.linearDriftPath 2) + PathLaws.linearDriftPath (2 * lam.1 i))

end KPZHorizon

end
