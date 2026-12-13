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

/-- `b419`: a bounded Borel real test on the specified measurable carrier. -/
def IsBoundedBorelTest {X : Type*} [MeasurableSpace X] (Φ : X → ℝ) : Prop :=
  Measurable Φ ∧ ∃ C : ℝ, ∀ p, |Φ p| ≤ C

end KPZErgodicity.AppendixCExtension

end
