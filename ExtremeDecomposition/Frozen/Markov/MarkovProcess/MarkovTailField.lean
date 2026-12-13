module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.PastLT

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

abbrev markovTailField {S : Type*} [LinearOrder S] (E : S → Type*)
    [∀ s, MeasurableSpace (E s)] := ⨅ s : S, pastLT E s

end ExtremeDecomposition

end
