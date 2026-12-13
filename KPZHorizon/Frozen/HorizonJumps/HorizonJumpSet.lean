module

public import PathLaws.Frozen.KH.MeasurableJumpSet.JumpSet
public import KPZHorizon.Frozen.HorizonJumps.HorizonEdgePath

@[expose] public section

open MeasureTheory

namespace KPZHorizon

def horizonJumpSet (F : HorizonPath) : Set ℝ :=
  PathLaws.Monotone.jumpSet (horizonEdgePath F 0 1)

end KPZHorizon

end
