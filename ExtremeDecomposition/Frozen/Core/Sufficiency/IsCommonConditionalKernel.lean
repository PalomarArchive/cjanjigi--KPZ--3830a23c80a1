module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

def IsCommonConditionalKernel {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (m₀ : MeasurableSpace Ω) (Q : @MarkovKernel Ω m) : Prop :=
  m₀ ≤ m ∧ ∀ P ∈ M, ∀ A : Set Ω, MeasurableSet[m] A →
    Integrable (A.indicator (fun _ : Ω => (1 : ℝ))) (P : @Measure Ω m) ∧
      (P : @Measure Ω m)[A.indicator (fun _ : Ω => (1 : ℝ)) | m₀] =ᵐ[(P : @Measure Ω m)]
        fun ω => (Q.val ω A).toReal

end ExtremeDecomposition

end
