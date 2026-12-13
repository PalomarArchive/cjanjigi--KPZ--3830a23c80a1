module

public import PathLaws.Frozen.BI.P8KilledHalfLine.VarianceTwoPathEval
public import Mathlib.Probability.Process.HittingTime

@[expose] public section

namespace PathLaws

open MeasureTheory
open scoped NNReal

noncomputable section

def firstZeroTime (a : ℝ≥0) : C(ℝ≥0, ℝ) → WithTop ℝ≥0 :=
  hittingAfter (varianceTwoPathEval a) ({0} : Set ℝ) 0

end

end PathLaws

end
