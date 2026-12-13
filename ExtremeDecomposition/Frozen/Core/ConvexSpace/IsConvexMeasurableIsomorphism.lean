module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.ConvexSpace.PreservesConvexStructure

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ExtremeDecomposition.PositiveFunctions

def IsConvexMeasurableIsomorphism {Z W : Type*}
    (M : Set (Z → ℝ≥0∞)) (N : Set (W → ℝ≥0∞))
    [MeasurableSpace M] [MeasurableSpace N] (T : M ≃ N) : Prop :=
  PreservesConvexStructure M N T ∧ PreservesConvexStructure N M T.symm

end ExtremeDecomposition.PositiveFunctions

end
