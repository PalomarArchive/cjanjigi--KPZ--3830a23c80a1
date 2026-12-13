module

public import PathLaws.Frozen.BI.P8KilledHalfLine.FirstZeroTime

@[expose] public section

namespace PathLaws

open MeasureTheory Set
open scoped NNReal ENNReal

def killedSurvivalEvent (a u : ℝ≥0) : Set C(ℝ≥0, ℝ) :=
  {w | (u : WithTop ℝ≥0) < firstZeroTime a w}

end PathLaws

end
