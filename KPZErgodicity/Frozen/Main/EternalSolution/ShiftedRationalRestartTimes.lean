module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace KPZErgodicity

def shiftedRationalRestartTimes (r : ℝ) : Set ℝ :=
  Set.range (fun q : ℚ => (q : ℝ) + r)

end KPZErgodicity

end
