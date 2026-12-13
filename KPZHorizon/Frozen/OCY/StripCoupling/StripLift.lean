module
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace KPZHorizon

noncomputable def stripLift (f : ℤ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  f (⌊z.1⌋, z.2)

end KPZHorizon

end
