module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs

@[expose] public section

namespace KPZErgodicity.AppendixC

noncomputable section

/-- The strictly negative ray, used for limits in `W1`--`W''` and `G1`--`G2`. -/
abbrev NegativeReal := Set.Iio (0 : ℝ)

end

end KPZErgodicity.AppendixC

end
