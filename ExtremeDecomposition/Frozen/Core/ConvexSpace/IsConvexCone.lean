module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.ConvexSpace.HasMeasurableEvaluations
public import ExtremeDecomposition.Frozen.Core.ConvexSpace.IsGeneralizedBarycentre

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ExtremeDecomposition.PositiveFunctions

def IsConvexCone {Z : Type*} (M : Set (Z → ℝ≥0∞)) [MeasurableSpace M] : Prop :=
  HasMeasurableEvaluations M ∧ ∀ μ : Measure M, IsFiniteMeasure μ →
    ∃ φ : M, IsGeneralizedBarycentre M μ φ.val

end ExtremeDecomposition.PositiveFunctions

end
