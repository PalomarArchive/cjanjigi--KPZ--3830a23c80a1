module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsBoundedMeasurable
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.KernelActsOnFunction

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

def AreMEquivalentOperators {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (Q Q' : @MarkovKernel Ω m) : Prop :=
  ∀ f : Ω → ℝ, IsBoundedMeasurable m f →
    ∃ Qf Q'f : Ω → ℝ, @KernelActsOnFunction Ω m Q f Qf ∧ @KernelActsOnFunction Ω m Q' f Q'f ∧
      ∀ P ∈ M, Qf =ᵐ[(P : @Measure Ω m)] Q'f

end ExtremeDecomposition

end
