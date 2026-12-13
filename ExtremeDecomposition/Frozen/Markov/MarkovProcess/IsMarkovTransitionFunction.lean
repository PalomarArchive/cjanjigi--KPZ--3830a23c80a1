module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.TransitionKernels

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

def IsMarkovTransitionFunction {S : Type*} [LinearOrder S] {E : S → Type*}
    [∀ s, MeasurableSpace (E s)] (p : TransitionKernels E) : Prop :=
  (∀ s t (h : s < t), IsMarkovKernel (p s t h)) ∧
    ∀ s t u (hst : s < t) (htu : t < u),
      p s u (hst.trans htu) = p t u htu ∘ₖ p s t hst

end ExtremeDecomposition

end
