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

def is_normalized_sd_boundary (β : PositiveTemperature) (B : Environment)
    (n : ℤ) (f Z : C(ℝ, ℝ)) : Prop :=
  ∃ h : boundary_path_domain B β n f,
    0 < (zBoundary B β n f 0 (h 0)).1 ∧
      ∀ y : ℝ, Z y = (zBoundary B β n f y (h y)).1 /
        (zBoundary B β n f 0 (h 0)).1

end KPZHorizon

end
