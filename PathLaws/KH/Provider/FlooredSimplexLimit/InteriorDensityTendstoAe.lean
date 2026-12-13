module

public import PathLaws.Integration.FlooredSimplexInterior

@[expose] public section

open MeasureTheory Filter

namespace PathLaws.FlooredSimplex

/-- H `892`: the interior floored density converges almost everywhere. -/
theorem interior_density_tendsto_ae_provider (k : ℕ) (L : ℝ) (hL : 0 < L)
    (m : ℕ+ → ℤ) (hm : ∀ N, |endpointOffset L N (m N)| ≤ 1) :
    ∀ᵐ v : Fin k → ℝ ∂volume,
      Tendsto (fun N : ℕ+ =>
        (interiorSimplex k L N).indicator (flooredDensity k N (m N)) v)
        atTop (nhds (limitDensity k L v)) :=
  interior_density_tendsto_ae_impl k L hL m hm

end PathLaws.FlooredSimplex

end
