module

public import GaussianAnalysis.Frozen.BI.A6aTimeCellProducts.TensorKernel
public import Mathlib.Data.Fintype.Order

@[expose] public section

open scoped BigOperators

namespace GaussianAnalysis

noncomputable def distinctCellKernel {T : Type*} {m : ℕ}
    (f : Fin m → T → ℝ) (n : ℕ) (z : Fin n → T) : ℝ := by
  classical
  exact ∑ a ∈ (Finset.univ : Finset (Fin n → Fin m)).filter StrictMono,
    tensorKernel (fun i => f (a i)) z

end GaussianAnalysis

end
