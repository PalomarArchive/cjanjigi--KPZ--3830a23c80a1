module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Order.Cadlag
public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.SemiDiscreteKernel.Environment

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology PathLaws PathLaws.Queues PathLaws.Polymer.SemiDiscrete
universe u

namespace KPZHorizon

noncomputable def expProfile (β : PositiveTemperature) (f : C(ℝ, ℝ)) : C(ℝ, ℝ) where
  toFun y := Real.exp (β.1 * f y)
  continuous_toFun := Real.continuous_exp.comp (continuous_const.mul f.continuous)

end KPZHorizon

end
