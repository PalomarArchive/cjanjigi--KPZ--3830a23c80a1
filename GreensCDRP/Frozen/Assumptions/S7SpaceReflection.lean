module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace GreensCDRP

def spaceReflectionFun (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => f (p.1, -p.2)

end GreensCDRP

end
