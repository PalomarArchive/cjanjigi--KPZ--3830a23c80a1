module

public import PathLaws.Frozen.BI.P8KilledHalfLine.FirstZeroTime

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

noncomputable section

def survivalEndpointEvent (v : Ioi (0 : ℝ)) (a : ℝ≥0)
    (A : Set ℝ) : Set C(ℝ≥0, ℝ) :=
  {w | (v.1.toNNReal : WithTop ℝ≥0) < firstZeroTime a w ∧
    varianceTwoPathEval a v.1.toNNReal w ∈ A}

end

end PathLaws

end
