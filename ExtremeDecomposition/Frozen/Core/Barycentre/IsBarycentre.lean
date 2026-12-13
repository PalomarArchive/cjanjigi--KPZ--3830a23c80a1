module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.GiryMonad

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

def IsBarycentre {Ω : Type*} [MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) (μ : ProbabilityMeasure M)
    (P : ProbabilityMeasure Ω) : Prop :=
  ∀ A : Set Ω, MeasurableSet A →
    Measurable (fun R : M => (R.val : Measure Ω) A) ∧
      (P : Measure Ω) A = ∫⁻ R : M, (R.val : Measure Ω) A ∂(μ : Measure M)

end ExtremeDecomposition

end
