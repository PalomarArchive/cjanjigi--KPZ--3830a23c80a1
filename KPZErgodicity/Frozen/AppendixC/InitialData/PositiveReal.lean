module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs

@[expose] public section

namespace KPZErgodicity.AppendixC

noncomputable section

/-- The paper's strictly positive real values, used for `g` in `specialW`. -/
abbrev PositiveReal := Set.Ioi (0 : ℝ)

end

end KPZErgodicity.AppendixC

end
