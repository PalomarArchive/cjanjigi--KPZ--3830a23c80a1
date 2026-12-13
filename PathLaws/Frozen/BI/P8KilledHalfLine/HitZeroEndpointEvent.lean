module

public import PathLaws.Frozen.BI.P8KilledHalfLine.FirstZeroTime

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

noncomputable section

def hitZeroEndpointEvent (v : Ioi (0 : ℝ)) (a : ℝ≥0)
    (A : Set ℝ) : Set C(ℝ≥0, ℝ) :=
  {w | firstZeroTime a w ≤ (v.1.toNNReal : WithTop ℝ≥0) ∧
    varianceTwoPathEval a v.1.toNNReal w ∈ A}

end

end PathLaws

end
