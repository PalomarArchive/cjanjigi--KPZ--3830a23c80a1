module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace GreensCDRP

def shearFun (s ν : ℝ) (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => f (p.1, p.2 + ν * (p.1 - s))

end GreensCDRP

end
