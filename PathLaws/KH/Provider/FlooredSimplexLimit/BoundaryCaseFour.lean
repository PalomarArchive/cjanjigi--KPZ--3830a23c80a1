module

public import PathLaws.Integration.FlooredSimplexLimit

@[expose] public section

open MeasureTheory Filter

namespace PathLaws.FlooredSimplex

/-- H `lem:int_conv`, Case 4, and KH-E50: two small transformed gaps give a vanishing mass. -/
theorem boundary_case_four_provider (k : ℕ) (hk : 2 ≤ k) (L : ℝ) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ+ in atTop,
      ∀ m : ℤ, |endpointOffset L N m| ≤ 1 →
        ∀ A : Finset (Fin k), A.card = 1 →
          IntegrableOn (flooredDensity k N m) (boundaryCell k L N m A true) ∧
            (∫ v in boundaryCell k L N m A true, flooredDensity k N m v) ≤
              C / Real.sqrt (N : ℝ) :=
by
  exact boundary_case_four_impl k hk L hL

end PathLaws.FlooredSimplex

end
