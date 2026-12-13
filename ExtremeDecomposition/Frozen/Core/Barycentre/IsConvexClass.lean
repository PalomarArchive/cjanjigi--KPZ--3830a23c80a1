module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsBarycentre

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

def IsConvexClass {Ω : Type*} [MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) : Prop :=
  ∀ μ : ProbabilityMeasure M, ∃ P : M, IsBarycentre M μ P.val

end ExtremeDecomposition

end
