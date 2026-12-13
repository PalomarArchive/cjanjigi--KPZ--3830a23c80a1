module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsBarycentre

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

def IsExtremePoint {Ω : Type*} [MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) (P : ProbabilityMeasure Ω) : Prop :=
  ∃ hP : P ∈ M, ∀ μ : ProbabilityMeasure M, IsBarycentre M μ P →
    (μ : Measure M) = Measure.dirac (⟨P, hP⟩ : M)

end ExtremeDecomposition

end
