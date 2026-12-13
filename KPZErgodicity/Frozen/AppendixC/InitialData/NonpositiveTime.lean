module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs

@[expose] public section

namespace KPZErgodicity.AppendixC

noncomputable section

/-- The paper's time domain `ℝ₋ = (-∞, 0]` in `def:initF`. -/
abbrev NonpositiveTime := Set.Iic (0 : ℝ)

end

end KPZErgodicity.AppendixC

end
