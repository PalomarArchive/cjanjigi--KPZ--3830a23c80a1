module

public import PathLaws.Frozen.KH.MeasurableJumpSet.JumpSet
public import KPZHorizon.Frozen.HorizonJumps.HorizonEdgePath
public import KPZHorizon.Frozen.HorizonJumps.HorizonJumpSet

@[expose] public section

open MeasureTheory

namespace KPZHorizon

def horizonRationalJumpEvent : Set HorizonPath :=
  {F | (horizonJumpSet F).Countable ∧ (horizonJumpSet F).Infinite ∧
    Dense (horizonJumpSet F) ∧
    ∀ x y : ℚ, x < y →
      PathLaws.Monotone.jumpSet (horizonEdgePath F (x : ℝ) (y : ℝ)) =
        horizonJumpSet F}

end KPZHorizon

end
