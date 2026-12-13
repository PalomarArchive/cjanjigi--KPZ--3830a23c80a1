module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Core.Sufficiency.KernelRow

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

def HasRowsInClass {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (Q : @MarkovKernel Ω m) : Prop :=
  ∀ P ∈ M, ∀ᵐ ω ∂(P : @Measure Ω m), @kernelRow Ω m Q ω ∈ M

end ExtremeDecomposition

end
