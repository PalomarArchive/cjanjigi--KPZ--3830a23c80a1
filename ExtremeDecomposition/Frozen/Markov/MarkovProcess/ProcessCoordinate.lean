module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.ProcessPath

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

def processCoordinate {S : Type*} {E : S → Type*} (s : S) (ω : ProcessPath E) : E s := ω s

end ExtremeDecomposition

end
