module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsBoundedMeasurable
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.KernelActsOnFunction

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

def IsSufficientStatisticFor {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (m₀ : MeasurableSpace Ω) (Q : @MarkovKernel Ω m) : Prop :=
  m₀ ≤ m ∧ ∀ f : Ω → ℝ, IsBoundedMeasurable m f →
    ∃ Qf : Ω → ℝ, @KernelActsOnFunction Ω m Q f Qf ∧
      ∀ P ∈ M, Integrable f (P : @Measure Ω m) ∧
        (P : @Measure Ω m)[f | m₀] =ᵐ[(P : @Measure Ω m)] Qf

end ExtremeDecomposition

end
