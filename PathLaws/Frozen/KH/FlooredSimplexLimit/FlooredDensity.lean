module

public import PathLaws.Frozen.KH.FlooredSimplexLimit.FlooredWeight

@[expose] public section

namespace PathLaws.FlooredSimplex

noncomputable def flooredDensity (k : ℕ) (N : ℕ+) (m : ℤ) (v : Fin k → ℝ) : ℝ := by
  classical
  exact if h : v ∈ flooredSimplex k N m then flooredWeight k N m ⟨v, h⟩ else 0

end PathLaws.FlooredSimplex

end
