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
public import PathLaws.Frozen.KH.QueueScaling.TTransform
public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.WholeLineProducts.BundleProfiles

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology PathLaws.Queues

namespace KPZHorizon

noncomputable def horizonRescaledProfiles (γ : PositiveTemperature) (α : ℝ)
    {k : ℕ} (lam : OrderedDrifts k) (F : HorizonPath) : C(ℝ, Fin k → ℝ) :=
  PathLaws.WholeLine.bundleProfiles (fun i =>
    (tTransform γ (-γ.1 * α) (F.1 (α + γ.1⁻¹ * lam.1 i))).comp
      (PathLaws.linearDriftPath 2))

end KPZHorizon

end
