module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsMNull
public import ExtremeDecomposition.Frozen.Core.Sufficiency.KernelRow

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

def HasCommonFullSetOfRowsInClass {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (Q : @MarkovKernel Ω m) : Prop :=
  ∃ E : Set Ω, MeasurableSet[m] E ∧ @IsMNull Ω m M Eᶜ ∧
    ∀ ω ∈ E, @kernelRow Ω m Q ω ∈ M

end ExtremeDecomposition

end
