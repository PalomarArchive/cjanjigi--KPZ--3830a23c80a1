module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Core.Sufficiency.KernelRow

@[expose] public section

open MeasureTheory Set

namespace ExtremeDecomposition

def IsKernelLaw {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (Q : @MarkovKernel Ω m)
    (P : @ProbabilityMeasure Ω m) (μ : ProbabilityMeasure M) : Prop :=
  ∀ Γ : Set M, MeasurableSet Γ →
    NullMeasurableSet {ω : Ω | ∃ R : M, R ∈ Γ ∧ @kernelRow Ω m Q ω = R.val} (P : @Measure Ω m) ∧
      (μ : Measure M) Γ =
        (P : @Measure Ω m) {ω : Ω | ∃ R : M, R ∈ Γ ∧ @kernelRow Ω m Q ω = R.val}

end ExtremeDecomposition

end
