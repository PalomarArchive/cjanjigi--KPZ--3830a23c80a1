module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Data.List.Chain
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.TransitionKernels

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

noncomputable def cylinderKernel {S : Type*} [LinearOrder S] {E : S → Type*}
    [∀ s, MeasurableSpace (E s)] (p : TransitionKernels E)
    (A : ∀ t, Set (E t)) (hA : ∀ t, MeasurableSet (A t)) :
    (s : S) → (ts : List S) → (s :: ts).IsChain (· < ·) → Kernel (E s) PUnit.{1}
  | s, [], _ => Kernel.discard (E s)
  | s, t :: ts, h => cylinderKernel p A hA t ts h.tail ∘ₖ (p s t h.rel).restrict (hA t)

end ExtremeDecomposition

end
