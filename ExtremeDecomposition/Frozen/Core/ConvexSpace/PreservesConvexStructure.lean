module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import ExtremeDecomposition.Frozen.Core.ConvexSpace.IsBarycentre

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ExtremeDecomposition.PositiveFunctions

def PreservesConvexStructure {Z W : Type*} (M : Set (Z → ℝ≥0∞)) (N : Set (W → ℝ≥0∞))
    [MeasurableSpace M] [MeasurableSpace N] (T : M → N) : Prop :=
  Measurable T ∧ ∀ (μ : ProbabilityMeasure M) (φ : M), IsBarycentre M μ φ.val →
    IsBarycentre N (μ.map T) (T φ).val

end ExtremeDecomposition.PositiveFunctions

end
