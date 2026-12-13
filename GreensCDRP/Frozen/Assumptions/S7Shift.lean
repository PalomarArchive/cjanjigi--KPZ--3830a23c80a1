module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace GreensCDRP

def shiftFun (s y : ℝ) (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => f (p.1 + s, p.2 + y)

end GreensCDRP

end
