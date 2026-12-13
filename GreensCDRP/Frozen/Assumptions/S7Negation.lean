module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace GreensCDRP

def negationFun (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => -f p

end GreensCDRP

end
