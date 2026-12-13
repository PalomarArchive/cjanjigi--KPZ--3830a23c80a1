module

public import Mathlib.Basic.NNReal.Basic

@[expose] public section

namespace PathLaws

open scoped NNReal

noncomputable section

def halfLineGreenKernel (a b : ℝ≥0) : ℝ :=
  min (a : ℝ) (b : ℝ)

end

end PathLaws

end
