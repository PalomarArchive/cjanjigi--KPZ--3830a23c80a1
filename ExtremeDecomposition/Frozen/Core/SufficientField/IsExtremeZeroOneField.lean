module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.SufficientField.IsExtremeZeroOneEvent

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory NNReal

namespace ExtremeDecomposition

def IsExtremeZeroOneField {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (m₁ : MeasurableSpace Ω) : Prop :=
  ∀ A : Set Ω, MeasurableSet[m₁] A ↔ @IsExtremeZeroOneEvent Ω m M A

end ExtremeDecomposition

end
