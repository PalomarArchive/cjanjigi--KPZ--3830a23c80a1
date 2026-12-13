module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.ConvexSpace.HasMeasurableEvaluations
public import ExtremeDecomposition.Frozen.Core.ConvexSpace.IsBarycentre

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ExtremeDecomposition.PositiveFunctions

def IsConvexMeasurableSpace {Z : Type*} (M : Set (Z → ℝ≥0∞)) [MeasurableSpace M] : Prop :=
  HasMeasurableEvaluations M ∧
    ∀ μ : ProbabilityMeasure M, ∃ φ : M, IsBarycentre M μ φ.val

end ExtremeDecomposition.PositiveFunctions

end
