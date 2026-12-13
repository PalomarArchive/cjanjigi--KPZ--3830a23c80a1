module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Barycentre.PreservesConvexStructure

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

def IsConvexMeasurableIsomorphism {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (M : Set (ProbabilityMeasure Ω)) (N : Set (ProbabilityMeasure Ξ)) (T : M ≃ N) : Prop :=
  PreservesConvexStructure M N T ∧ PreservesConvexStructure N M T.symm

end ExtremeDecomposition

end
