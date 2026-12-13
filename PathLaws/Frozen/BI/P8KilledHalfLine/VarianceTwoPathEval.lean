module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace PathLaws

open scoped NNReal

noncomputable section

def varianceTwoPathEval (a : ℝ≥0) (u : ℝ≥0)
    (w : C(ℝ≥0, ℝ)) : ℝ :=
  (a : ℝ) + Real.sqrt 2 * w u

end

end PathLaws

end
