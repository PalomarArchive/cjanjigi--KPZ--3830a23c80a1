module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsBarycentre
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsConvexClass
public import ExtremeDecomposition.Frozen.Core.Barycentre.ExtremePoints
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsConcentratedOn

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

def IsSimplex {Ω : Type*} [MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) : Prop :=
  IsConvexClass M ∧ MeasurableSet {P : M | P.val ∈ extremePoints M} ∧
    ∀ P : M, ∃! μ : ProbabilityMeasure M,
      IsBarycentre M μ P.val ∧ IsConcentratedOn μ {R : M | R.val ∈ extremePoints M}

end ExtremeDecomposition

end
