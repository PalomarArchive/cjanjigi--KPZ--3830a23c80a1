module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

def IsTrivialOn {Ω : Type*} [m : MeasurableSpace Ω]
    (P : @ProbabilityMeasure Ω m) (m₀ : MeasurableSpace Ω) : Prop :=
  m₀ ≤ m ∧ ∀ A : Set Ω, MeasurableSet[m₀] A →
    (P : @Measure Ω m) A = 0 ∨ (P : @Measure Ω m) A = 1

end ExtremeDecomposition

end
