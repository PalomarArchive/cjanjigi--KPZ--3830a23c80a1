module

public import KPZHorizon.Frozen.Horizon.HorizonPath
public import KPZHorizon.Frozen.SemiDiscrete.ExpProfile
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Order.Cadlag
public import PathLaws.Frozen.KH.Cadlag.CoordinateMeasurableSpace
public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.SemiDiscreteKernel.Environment
public import PathLaws.Frozen.KH.WholeLineProducts.BundleProfiles

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology PathLaws PathLaws.Queues PathLaws.Polymer.SemiDiscrete
universe u

namespace KPZHorizon

noncomputable def horizonExpProjection (β : PositiveTemperature) {k : ℕ}
    (lam : Fin k → ℝ) (F : HorizonPath) : C(ℝ, Fin k → ℝ) :=
  PathLaws.WholeLine.bundleProfiles (fun i => expProfile β (F.1 (lam i)))

end KPZHorizon

end
