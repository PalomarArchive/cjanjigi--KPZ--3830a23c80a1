module

public import Mathlib
public import PathLaws.Frozen.KM.OCYEnsemble.PositiveTime

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.Polymer.OCY

abbrev ExteriorPaths (N : ℕ) (a b : ℝ) :=
  (Fin N → C(PositiveTime, ℝ)) ×
    C({t : PositiveTime // t.1 ≤ a}, ℝ) × C({t : PositiveTime // b ≤ t.1}, ℝ)

end PathLaws.Polymer.OCY

end
