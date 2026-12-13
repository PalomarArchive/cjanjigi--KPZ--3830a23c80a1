module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

def IsConcentratedOn {X : Type*} [MeasurableSpace X]
    (μ : ProbabilityMeasure X) (S : Set X) : Prop :=
  ∀ᵐ x ∂(μ : Measure X), x ∈ S

end ExtremeDecomposition

end
