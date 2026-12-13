module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

def IsMNull {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (A : Set Ω) : Prop :=
  MeasurableSet[m] A ∧ ∀ P ∈ M, (P : @Measure Ω m) A = 0

end ExtremeDecomposition

end
