module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.TransitionKernels

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

noncomputable def discreteTransitions {E : Type*} [MeasurableSpace E]
    (p : MarkovKernel E) : TransitionKernels (fun _ : ℤ => E) :=
  fun s t _hst => p.val ^ (t - s).toNat

end ExtremeDecomposition

end
