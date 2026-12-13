module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `UUdef`: coordinates (s,x,t,y) of the future cocycle, without ordering s,t. -/
abbrev RS (S : ℝ) := {q : ℝ × ℝ × ℝ × ℝ // S ≤ q.1 ∧ S ≤ q.2.2.1}

end KPZErgodicity.AppendixCExtension

end
