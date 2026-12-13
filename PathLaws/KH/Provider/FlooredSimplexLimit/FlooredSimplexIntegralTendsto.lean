module

public import PathLaws.Integration.FlooredSimplexLimit

@[expose] public section

open MeasureTheory Filter

namespace PathLaws.FlooredSimplex

/-- H `lem:int_conv`: the floored integrals converge after combining the interior and boundary limits. -/
theorem floored_simplex_integral_tendsto_provider (k : ℕ) (L : ℝ) (hL : 0 < L)
    (m : ℕ+ → ℤ) (hm : ∀ N, |endpointOffset L N (m N)| ≤ 1) :
    (∀ N : ℕ+, Integrable (flooredDensity k N (m N)) volume) ∧
      Integrable (limitDensity k L) volume ∧
      Tendsto (fun N : ℕ+ => ∫ v, flooredDensity k N (m N) v)
        atTop (nhds (∫ v, limitDensity k L v)) :=
by
  exact floored_simplex_integral_tendsto_impl k L hL m hm

end PathLaws.FlooredSimplex

end
