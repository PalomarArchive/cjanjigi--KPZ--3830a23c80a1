module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic

@[expose] public section

open scoped BigOperators

namespace GaussianAnalysis

noncomputable def chronologicalTensorKernel {S : Type*}
    (k : (ℝ × S) → ℝ) (n : ℕ) (z : Fin n → ℝ × S) : ℝ :=
  if StrictMono (fun i => (z i).1) then ∏ i, k (z i) else 0

end GaussianAnalysis

end
