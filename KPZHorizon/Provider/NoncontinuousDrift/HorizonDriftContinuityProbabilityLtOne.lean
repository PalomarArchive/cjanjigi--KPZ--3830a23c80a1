module

public import KPZHorizon.NoncontinuousDrift

@[expose] public section

open MeasureTheory PathLaws.Queues

namespace KPZHorizon

/-- H `cor:SHEjumps`, KH-E24: at every nonzero spatial point the
drift-indexed horizon has probability strictly below one of being continuous. -/
theorem horizon_drift_continuity_probability_lt_one_provider
    (y : ℝ) (hy : y ≠ 0) (β : PositiveTemperature)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ) :
    μ (horizonDriftContinuityEvent y) < 1 := by
  exact NoncontinuousDrift.probability_lt_one y hy β μ hμ

end KPZHorizon

end
