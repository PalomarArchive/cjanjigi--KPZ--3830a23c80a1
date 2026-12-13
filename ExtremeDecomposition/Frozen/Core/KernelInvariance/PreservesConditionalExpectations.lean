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

def PreservesConditionalExpectations {Ω : Type*} [m : MeasurableSpace Ω]
    (m₀ : MeasurableSpace Ω) (P : @ProbabilityMeasure Ω m) (Q : @MarkovKernel Ω m) : Prop :=
  m₀ ≤ m ∧ ∀ f : Ω → ℝ, IsBoundedMeasurable m f →
    ∃ Qf : Ω → ℝ, @KernelActsOnFunction Ω m Q f Qf ∧
      Integrable f (P : @Measure Ω m) ∧ Integrable Qf (P : @Measure Ω m) ∧
      (P : @Measure Ω m)[f | m₀] =ᵐ[(P : @Measure Ω m)] (P : @Measure Ω m)[Qf | m₀]

end ExtremeDecomposition

end
