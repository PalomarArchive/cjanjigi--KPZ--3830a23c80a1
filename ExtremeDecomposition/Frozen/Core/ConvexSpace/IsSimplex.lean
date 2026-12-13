module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.ConvexSpace.IsBarycentre
public import ExtremeDecomposition.Frozen.Core.ConvexSpace.IsConvexMeasurableSpace
public import ExtremeDecomposition.Frozen.Core.ConvexSpace.IsExtremePoint

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ExtremeDecomposition.PositiveFunctions

def IsSimplex {Z : Type*} (M : Set (Z → ℝ≥0∞)) [MeasurableSpace M] : Prop :=
  IsConvexMeasurableSpace M ∧ MeasurableSet {φ : M | IsExtremePoint M φ.val} ∧
    ∀ φ : M, ∃! μ : ProbabilityMeasure M,
      IsBarycentre M μ φ.val ∧ ∀ᵐ ψ ∂(μ : Measure M), IsExtremePoint M ψ.val

end ExtremeDecomposition.PositiveFunctions

end
