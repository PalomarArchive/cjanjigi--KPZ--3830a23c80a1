module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.PNat.Basic

@[expose] public section

namespace KPZHorizon

noncomputable def gridLevelGap (N : ℕ+) (s t : ℝ) : ℤ :=
  ⌊(N : ℝ) * t⌋ - ⌊(N : ℝ) * s⌋

end KPZHorizon

end
