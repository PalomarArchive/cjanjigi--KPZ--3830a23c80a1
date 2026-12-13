module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

def ArePEquivalent {Ω : Type*} [m : MeasurableSpace Ω]
    (P : @ProbabilityMeasure Ω m) (A B : Set Ω) : Prop :=
  MeasurableSet[m] A ∧ MeasurableSet[m] B ∧
    A.indicator (fun _ : Ω => (1 : ℝ)) =ᵐ[(P : @Measure Ω m)]
      B.indicator (fun _ : Ω => (1 : ℝ))

end ExtremeDecomposition

end
