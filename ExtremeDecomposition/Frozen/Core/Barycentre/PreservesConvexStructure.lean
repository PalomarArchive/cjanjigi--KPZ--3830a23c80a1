module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsBarycentre

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

def PreservesConvexStructure {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (M : Set (ProbabilityMeasure Ω)) (N : Set (ProbabilityMeasure Ξ)) (T : M → N) : Prop :=
  Measurable T ∧ ∀ (μ : ProbabilityMeasure M) (P : M), IsBarycentre M μ P.val →
    IsBarycentre N (μ.map T) (T P).val

end ExtremeDecomposition

end
