module

public import PathLaws.Integration.FlooredSimplexLimit

@[expose] public section

open MeasureTheory Filter

namespace PathLaws.FlooredSimplex

/-- H `lem:int_conv`: the finite boundary partition has vanishing mass. -/
theorem boundary_integral_tendsto_zero_provider (k : ℕ) (L : ℝ) (hL : 0 < L)
    (m : ℕ+ → ℤ) (hm : ∀ N, |endpointOffset L N (m N)| ≤ 1) :
    (∀ N : ℕ+, IntegrableOn (flooredDensity k N (m N))
      (boundarySimplex k L N (m N))) ∧
      Tendsto (fun N : ℕ+ =>
        ∫ v in boundarySimplex k L N (m N), flooredDensity k N (m N) v)
        atTop (nhds 0) :=
by
  exact boundary_integral_tendsto_zero_impl k L hL m hm

end PathLaws.FlooredSimplex

end
