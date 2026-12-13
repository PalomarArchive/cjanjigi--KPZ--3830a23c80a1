module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Order.Cadlag
public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.SemiDiscreteKernel.BoundaryPathDomain
public import PathLaws.Frozen.KH.SemiDiscreteKernel.Environment
public import PathLaws.Frozen.KH.SemiDiscreteKernel.ZBoundary

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology PathLaws PathLaws.Queues PathLaws.Polymer.SemiDiscrete
universe u

namespace KPZHorizon

noncomputable def sdLayerWeight (β : PositiveTemperature) (B : Environment)
    (n : ℕ) (f : C(ℝ, ℝ)) (h : boundary_path_domain B β (n : ℤ) f)
    (y : ℝ) (w : Set.Iic y) : ℝ :=
  Real.exp (β.1 * (B ((n : ℤ) + 1) y - B ((n : ℤ) + 1) w.1)) *
    (zBoundary B β (n : ℤ) f w.1 (h w.1)).1

end KPZHorizon

end
