module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

abbrev ProcessPath {S : Type*} (E : S → Type*) := (s : S) → E s

end ExtremeDecomposition

end
