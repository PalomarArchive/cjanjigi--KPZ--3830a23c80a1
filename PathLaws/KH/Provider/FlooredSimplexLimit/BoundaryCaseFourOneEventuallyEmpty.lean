module

public import PathLaws.Integration.FlooredSimplexBoundary

@[expose] public section

open Filter

namespace PathLaws.FlooredSimplex

/-- H `lem:int_conv`, Case 4, and KH-E50: the one-dimensional cell with
both gaps small is eventually empty. -/
theorem boundary_case_four_one_eventually_empty_provider (L : ℝ) (hL : 0 < L) :
    ∀ᶠ N : ℕ+ in atTop, ∀ m : ℤ, ∀ A : Finset (Fin 1), A.card = 1 →
      boundaryCell 1 L N m A true = ∅ :=
  boundary_case_four_one_eventually_empty_impl L hL

end PathLaws.FlooredSimplex

end
