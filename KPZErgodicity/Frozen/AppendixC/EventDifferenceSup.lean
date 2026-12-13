module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

@[expose] public section

namespace KPZErgodicity.AppendixC

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-- The signed supremum over measurable events in `lm:var-dist`.
The set contains zero and is bounded above by one. -/
noncomputable def eventDifferenceSup {Ω : Type*} [MeasurableSpace Ω]
    (P Q : ProbabilityMeasure Ω) : ℝ :=
  sSup {d : ℝ | ∃ A : Set Ω, MeasurableSet A ∧
    d = (P : Measure Ω).real A - (Q : Measure Ω).real A}

end KPZErgodicity.AppendixC

end
