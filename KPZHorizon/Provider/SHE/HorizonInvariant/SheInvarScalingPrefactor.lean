module

public import KPZHorizon.SHE.InvariancePrefactor

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

/-- H, equation `872` (prefactor): provider for the invariant scaling identity. -/
theorem she_invar_scaling_prefactor_provider (β : PositiveTemperature) (N : ℕ+)
    (t x y : ℝ) :
    ocyScalingPrefactor N (sheInvarTemperature β N) 0 t x y =
      Real.sqrt (N : ℝ) * Real.exp
        (-((N : ℝ) + β.1 ^ 2 * Real.sqrt (N : ℝ) / 2) * t -
          sheInvarCenter β N * (y - x)) :=
  she_invar_scaling_prefactor_impl β N t x y

end KPZHorizon
