module

public import Mathlib.Probability.Kernel.Composition.Comp
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsBoundedMeasurable
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.KernelActsOnFunction

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory NNReal

namespace ExtremeDecomposition

def IsMeasurableMarkovSemigroup {Ω : Type*} [m : MeasurableSpace Ω]
    (V : ℝ≥0 → (@MarkovKernel Ω m)) : Prop :=
  (∀ s t : ℝ≥0,
    (V (s + t)).val = (V t).val ∘ₖ (V s).val) ∧
  ∀ f : Ω → ℝ, IsBoundedMeasurable m f →
    ∃ Vf : ℝ≥0 → Ω → ℝ,
      (∀ t, @KernelActsOnFunction Ω m (V t) f (Vf t)) ∧
      Measurable (fun p : ℝ≥0 × Ω => Vf p.1 p.2)

end ExtremeDecomposition

end
