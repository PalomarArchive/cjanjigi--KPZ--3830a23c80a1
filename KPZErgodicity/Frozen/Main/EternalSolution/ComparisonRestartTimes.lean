module

public import KPZErgodicity.Frozen.Main.EternalSolution.RationalRestartTimes
public import KPZErgodicity.Frozen.Main.EternalSolution.ShiftedRationalRestartTimes

@[expose] public section

namespace KPZErgodicity

def comparisonRestartTimes (r : ℝ) : Set ℝ :=
  rationalRestartTimes ∪ shiftedRationalRestartTimes r

end KPZErgodicity

end
