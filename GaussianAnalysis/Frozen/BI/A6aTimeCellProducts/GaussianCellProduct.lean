module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic

@[expose] public section

open scoped BigOperators

namespace GaussianAnalysis

noncomputable def gaussianCellProduct {H Ω : Type*} {m : ℕ}
    (W : H → Ω → ℝ) (f : Fin m → H) (ω : Ω) : ℝ :=
  ∏ i, (1 + W (f i) ω)

end GaussianAnalysis

end
