module

public import KPZHorizon.Frozen.HorizonJumps.HorizonEdgePath
public import KPZHorizon.Frozen.HorizonJumps.HorizonJumpSet

@[expose] public section

open MeasureTheory

namespace KPZHorizon

def horizonJumpEvent : Set HorizonPath :=
  {F | (horizonJumpSet F).Countable ∧ (horizonJumpSet F).Infinite ∧
    Dense (horizonJumpSet F) ∧
    ∀ x y : ℝ, x ≠ y → ∀ lam : ℝ,
      (¬ ContinuousAt (horizonEdgePath F x y).1 lam ↔ lam ∈ horizonJumpSet F)}

end KPZHorizon

end
