module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Barycentre.ExtremePoints

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory NNReal

namespace ExtremeDecomposition

def IsExtremeZeroOneEvent {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (A : Set Ω) : Prop :=
  MeasurableSet[m] A ∧ ∀ P ∈ @extremePoints Ω m M,
    (P : @Measure Ω m) A = 0 ∨ (P : @Measure Ω m) A = 1

end ExtremeDecomposition

end
