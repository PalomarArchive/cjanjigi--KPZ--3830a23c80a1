module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic

@[expose] public section

open scoped BigOperators

namespace GaussianAnalysis

noncomputable def tensorKernel {T : Type*} {n : ℕ}
    (f : Fin n → T → ℝ) (z : Fin n → T) : ℝ :=
  ∏ i, f i (z i)

end GaussianAnalysis

end
