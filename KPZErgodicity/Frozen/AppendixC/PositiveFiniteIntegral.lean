module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

@[expose] public section

namespace KPZErgodicity.AppendixC

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-- A positive finite Lebesgue integral, the explicit integral guard in `comp` and `comp2`. -/
noncomputable def positive_finite_integral (F : ℝ → ℝ) (S : Set ℝ) : Prop :=
  IntegrableOn F S volume ∧ 0 < ∫ x in S, F x

end KPZErgodicity.AppendixC

end
