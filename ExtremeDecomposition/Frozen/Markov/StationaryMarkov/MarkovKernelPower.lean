module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

noncomputable def markovKernelPower {E : Type*} [MeasurableSpace E]
    (p : MarkovKernel E) (n : ℕ) : MarkovKernel E :=
  ⟨p.val ^ n, by
    induction n with
    | zero =>
      change IsMarkovKernel Kernel.id
      infer_instance
    | succ n ih =>
      rw [pow_succ]
      change IsMarkovKernel ((p.val ^ n) ∘ₖ p.val)
      let : IsMarkovKernel p.val := p.property
      let : IsMarkovKernel (p.val ^ n) := ih
      infer_instance⟩

end ExtremeDecomposition

end
