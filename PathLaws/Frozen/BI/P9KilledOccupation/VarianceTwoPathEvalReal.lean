module

public import PathLaws.Frozen.BI.P8KilledHalfLine.VarianceTwoPathEval

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

noncomputable def varianceTwoPathEvalReal (d : ℝ) (u : ℝ≥0)
    (w : C(ℝ≥0, ℝ)) : ℝ :=
  d + varianceTwoPathEval 0 u w

end PathLaws

end
