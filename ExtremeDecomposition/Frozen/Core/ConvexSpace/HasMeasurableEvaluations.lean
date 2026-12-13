module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ExtremeDecomposition.PositiveFunctions

def HasMeasurableEvaluations {Z : Type*} (M : Set (Z → ℝ≥0∞))
    [MeasurableSpace M] : Prop :=
  ∀ z : Z, Measurable (fun φ : M => φ.val z)

end ExtremeDecomposition.PositiveFunctions

end
