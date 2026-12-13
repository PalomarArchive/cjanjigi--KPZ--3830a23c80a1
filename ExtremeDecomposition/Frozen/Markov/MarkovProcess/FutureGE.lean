module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.CoordinateField

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

abbrev futureGE {S : Type*} [LinearOrder S] (E : S → Type*)
    [∀ s, MeasurableSpace (E s)] (s : S) := coordinateField E (Set.Ici s)

end ExtremeDecomposition

end
