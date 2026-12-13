module

public import PathLaws.Integration.FlooredSimplexInterior

@[expose] public section

open MeasureTheory Filter

namespace PathLaws.FlooredSimplex

/-- H `lem:int_conv`: the interior integrals converge by the Dirichlet majorant. -/
theorem interior_integral_tendsto_provider (k : ℕ) (L : ℝ) (hL : 0 < L)
    (m : ℕ+ → ℤ) (hm : ∀ N, |endpointOffset L N (m N)| ≤ 1) :
    (∀ N : ℕ+, IntegrableOn (flooredDensity k N (m N)) (interiorSimplex k L N)) ∧
      Integrable (limitDensity k L) volume ∧
      Tendsto (fun N : ℕ+ => ∫ v in interiorSimplex k L N, flooredDensity k N (m N) v)
        atTop (nhds (∫ v, limitDensity k L v)) :=
by
  exact interior_integral_tendsto_impl k L hL m hm

end PathLaws.FlooredSimplex

end
