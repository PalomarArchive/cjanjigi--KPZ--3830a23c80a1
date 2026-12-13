module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.ProcessPath
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.TransitionKernels
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.FuturePath
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.IsFutureLaw
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.SpliceFuture

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

def IsSplicingKernel {S : Type*} [LinearOrder S] {E : S → Type*}
    [∀ s, MeasurableSpace (E s)] (p : TransitionKernels E) (s : S)
    (pi : MarkovKernel (ProcessPath E)) : Prop :=
  ∀ ω : ProcessPath E, ∃ Q : ProbabilityMeasure (FuturePath E s),
    IsFutureLaw p s (ω s) Q ∧ pi.val ω = (Q : Measure (FuturePath E s)).map (spliceFuture s ω)

end ExtremeDecomposition

end
