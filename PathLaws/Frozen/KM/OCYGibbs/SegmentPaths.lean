module

public import Mathlib

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.Polymer.OCY

abbrev SegmentPaths (a b : ℝ) := C(Set.Icc a b, ℝ)

end PathLaws.Polymer.OCY

end
