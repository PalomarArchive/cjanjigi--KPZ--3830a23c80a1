module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.ProcessPath
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.FuturePath

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

def restrictFuture {S : Type*} [LinearOrder S] {E : S → Type*}
    (s : S) (ω : ProcessPath E) : FuturePath E s := fun t => ω t.val

end ExtremeDecomposition

end
