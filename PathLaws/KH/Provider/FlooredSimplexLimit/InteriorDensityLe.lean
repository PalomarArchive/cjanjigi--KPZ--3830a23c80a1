module

public import PathLaws.Integration.FlooredSimplexInterior

@[expose] public section

namespace PathLaws.FlooredSimplex

/-- H `tibd` and `cbd`: the interior integrands have a Dirichlet majorant. -/
theorem interior_density_le_provider (k : ℕ) (L : ℝ) (hL : 0 < L)
    (N : ℕ+) (m : ℤ) (hm : |endpointOffset L N m| ≤ 1) :
    ∀ v : Fin k → ℝ,
      (interiorSimplex k L N).indicator (flooredDensity k N m) v ≤
        Real.sqrt 2 ^ (k + 1) * limitDensity k L v :=
  interior_density_le_impl k L hL N m hm

end PathLaws.FlooredSimplex

end
