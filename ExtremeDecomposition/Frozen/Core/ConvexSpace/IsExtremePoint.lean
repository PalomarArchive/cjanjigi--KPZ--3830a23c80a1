module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.ConvexSpace.IsBarycentre

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ExtremeDecomposition.PositiveFunctions

def IsExtremePoint {Z : Type*} (M : Set (Z → ℝ≥0∞)) [MeasurableSpace M]
    (φ : Z → ℝ≥0∞) : Prop :=
  ∃ hφ : φ ∈ M, ∀ μ : ProbabilityMeasure M, IsBarycentre M μ φ →
    (μ : Measure M) = Measure.dirac (⟨φ, hφ⟩ : M)

end ExtremeDecomposition.PositiveFunctions

end
