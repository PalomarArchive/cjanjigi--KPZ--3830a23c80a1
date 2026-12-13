module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Sufficiency.ArePEquivalent

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

def AreMEquivalentFields {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (m₁ m₂ : MeasurableSpace Ω) : Prop :=
  m₁ ≤ m ∧ m₂ ≤ m ∧ ∀ P ∈ M,
    (∀ A : Set Ω, MeasurableSet[m₁] A →
      ∃ B : Set Ω, MeasurableSet[m₂] B ∧ @ArePEquivalent Ω m P A B) ∧
    (∀ B : Set Ω, MeasurableSet[m₂] B →
      ∃ A : Set Ω, MeasurableSet[m₁] A ∧ @ArePEquivalent Ω m P A B)

end ExtremeDecomposition

end
