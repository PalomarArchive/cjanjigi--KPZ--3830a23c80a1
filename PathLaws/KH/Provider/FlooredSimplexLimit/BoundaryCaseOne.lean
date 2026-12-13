module

public import PathLaws.Integration.FlooredSimplexBoundary

@[expose] public section

open MeasureTheory Filter

namespace PathLaws.FlooredSimplex

/-- H `lem:int_conv`, Case 1: two or more small coordinates give a vanishing mass. -/
theorem boundary_case_one_provider (k : ℕ) (L : ℝ) (hL : 0 < L)
    (ell : ℕ) (hell : 2 ≤ ell) (hellk : ell ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ+ in atTop,
      ∀ m : ℤ, |endpointOffset L N m| ≤ 1 →
        ∀ A : Finset (Fin k), A.card = ell → ∀ b : Bool,
          IntegrableOn (flooredDensity k N m) (boundaryCell k L N m A b) ∧
            (∫ v in boundaryCell k L N m A b, flooredDensity k N m v) ≤
              C * (N : ℝ) ^ (-((ell : ℝ) - 1) / 2) :=
by
  exact boundary_case_one_impl k L hL ell hell hellk

end PathLaws.FlooredSimplex

end
