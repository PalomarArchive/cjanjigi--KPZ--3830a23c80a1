module

public import PathLaws.Frozen.KH.FlooredSimplexLimit.LimitWeight

@[expose] public section

namespace PathLaws.FlooredSimplex

noncomputable def limitDensity (k : ℕ) (L : ℝ) (v : Fin k → ℝ) : ℝ := by
  classical
  exact if h : v ∈ positiveSimplex k L then limitWeight k L ⟨v, h⟩ else 0

end PathLaws.FlooredSimplex

end
