module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

def IsSeparableClass {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) : Prop :=
  ∃ 𝒜 : Set (Set Ω), 𝒜.Countable ∧ (∀ A ∈ 𝒜, MeasurableSet[m] A) ∧
    ∀ P ∈ M, ∀ R ∈ M, (∀ A ∈ 𝒜, (P : @Measure Ω m) A = (R : @Measure Ω m) A) → P = R

end ExtremeDecomposition

end
