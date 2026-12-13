module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

def HasConditionalKernelLimit {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (m₀ : MeasurableSpace Ω)
    (Qn : ℕ → @MarkovKernel Ω m) (f : Ω → ℝ) : Prop :=
  m₀ ≤ m ∧ @Measurable Ω ℝ m inferInstance f ∧
    ∀ P ∈ M, Integrable f (P : @Measure Ω m) ∧
    ∀ᵐ ω ∂(P : @Measure Ω m),
      (∀ n : ℕ, Integrable f ((Qn n).val ω)) ∧
      Tendsto (fun n => ∫ ω', f ω' ∂((Qn n).val ω)) atTop
        (𝓝 ((P : @Measure Ω m)[f | m₀] ω))

end ExtremeDecomposition

end
