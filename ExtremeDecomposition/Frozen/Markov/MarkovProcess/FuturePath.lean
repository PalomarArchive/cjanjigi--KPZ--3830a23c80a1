module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

abbrev FuturePath {S : Type*} [LinearOrder S] (E : S → Type*) (s : S) :=
  (t : Set.Ioi s) → E t.val

end ExtremeDecomposition

end
