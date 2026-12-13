module

public import PathLaws.Integration.FlooredSimplexBoundary

@[expose] public section

open MeasureTheory Filter

namespace PathLaws.FlooredSimplex

/-- H `lem:int_conv`, Case 2: one small coordinate is controlled by a Beta section. -/
theorem boundary_case_two_provider (k : ℕ) (hk : 0 < k) (L : ℝ) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ+ in atTop,
      ∀ m : ℤ, |endpointOffset L N m| ≤ 1 →
        ∀ A : Finset (Fin k), A.card = 1 →
          IntegrableOn (flooredDensity k N m) (boundaryCell k L N m A false) ∧
            (∫ v in boundaryCell k L N m A false, flooredDensity k N m v) ≤
              C / Real.sqrt (N : ℝ) :=
by
  exact boundary_case_two_impl k hk L hL

end PathLaws.FlooredSimplex

end
