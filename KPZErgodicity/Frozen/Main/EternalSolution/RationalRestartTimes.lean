module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace KPZErgodicity

def rationalRestartTimes : Set ℝ := Set.range (fun q : ℚ => (q : ℝ))

end KPZErgodicity

end
