module

public import PathLaws.Integration.FlooredSimplexBoundary

@[expose] public section

open Filter

namespace PathLaws.FlooredSimplex

/-- H `impst`: the cell with all small coordinates and a small terminal gap
is eventually empty. -/
theorem all_small_cell_eventually_empty_provider (k : ℕ) (L : ℝ) (hL : 0 < L) :
    ∀ᶠ N : ℕ+ in atTop, ∀ m : ℤ,
      boundaryCell k L N m Finset.univ true = ∅ :=
  all_small_cell_eventually_empty_impl k L hL

end PathLaws.FlooredSimplex

end
