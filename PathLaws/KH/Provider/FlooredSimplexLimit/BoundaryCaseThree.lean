module

public import PathLaws.Integration.FlooredSimplexLimit

@[expose] public section

open MeasureTheory Filter

namespace PathLaws.FlooredSimplex

/-- H `lem:int_conv`, Case 3: exchanging a coordinate with the terminal gap gives a vanishing mass. -/
theorem boundary_case_three_provider (k : ℕ) (hk : 0 < k) (L : ℝ) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ+ in atTop,
      ∀ m : ℤ, |endpointOffset L N m| ≤ 1 →
        IntegrableOn (flooredDensity k N m) (boundaryCell k L N m ∅ true) ∧
          (∫ v in boundaryCell k L N m ∅ true, flooredDensity k N m v) ≤
            C / Real.sqrt (N : ℝ) :=
by
  exact boundary_case_three_impl k hk L hL

end PathLaws.FlooredSimplex

end
