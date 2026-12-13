module

public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace KPZInvariance

noncomputable def shiftedPathWeight {X : Type*} (L c : X → ℝ) (a : ℝ) (X₁ : X) : ℝ :=
  L X₁ * Real.exp (a * c X₁)

end KPZInvariance

end
