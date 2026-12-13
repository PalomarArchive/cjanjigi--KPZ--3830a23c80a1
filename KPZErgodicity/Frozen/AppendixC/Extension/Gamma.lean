module

public import GreensCDRP.Frozen.Assumptions.StrictTimeOrderedQuadruples
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `sec:unique`: Γ, with the Green coordinate on strictly ordered times. -/
abbrev Gamma := C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) × C(ℝ × ℝ × ℝ × ℝ, ℝ)

end KPZErgodicity.AppendixCExtension

end
