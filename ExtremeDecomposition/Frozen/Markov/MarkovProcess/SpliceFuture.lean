module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.ProcessPath
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.FuturePath

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

def spliceFuture {S : Type*} [LinearOrder S] {E : S → Type*} (s : S)
    (ω : ProcessPath E) (y : FuturePath E s) : ProcessPath E :=
  fun t => if h : s < t then y ⟨t, h⟩ else ω t

end ExtremeDecomposition

end
