module

public import Mathlib.Probability.Kernel.Composition.Comp
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsBoundedMeasurable
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.KernelActsOnFunction

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory NNReal

namespace ExtremeDecomposition

def IsMeasurableMarkovGroup {Ω : Type*} [m : MeasurableSpace Ω]
    (V : ℝ → (@MarkovKernel Ω m)) : Prop :=
  (∀ s t : ℝ, (V (s + t)).val = (V t).val ∘ₖ (V s).val) ∧
    ∀ f : Ω → ℝ, IsBoundedMeasurable m f →
      ∃ Vf : ℝ → Ω → ℝ, (∀ t, @KernelActsOnFunction Ω m (V t) f (Vf t)) ∧
        Measurable (fun p : ℝ × Ω => Vf p.1 p.2)

end ExtremeDecomposition

end
