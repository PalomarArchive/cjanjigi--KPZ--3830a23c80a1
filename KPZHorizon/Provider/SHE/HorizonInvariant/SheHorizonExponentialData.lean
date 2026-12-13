module

public import KPZHorizon.SHE.HorizonExponentialData

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open PathLaws.Queues

namespace KPZHorizon

/-- H `873`, KH-E54: exact moments and admissibility of horizon exponential data. -/
theorem she_horizon_exponential_data_provider (β : PositiveTemperature)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ)
    (k : ℕ) (lam : OrderedDrifts k) :
    (∀ (i : Fin k) (x : ℝ),
      Integrable (fun H => horizonExpProjection β lam.1 H x i) μ ∧
      (∫ H, horizonExpProjection β lam.1 H x i ∂μ) =
        Real.exp (β.1 * lam.1 i * x + β.1 ^ 2 * |x| / 2)) ∧
    (∀ i : Fin k, boundary_mean_growth μ
      (fun H x => horizonExpProjection β lam.1 H x i)) ∧
    (∀ᵐ H ∂μ, ∀ i : Fin k, GreensCDRP.she_initial_data
      (fun x => horizonExpProjection β lam.1 H x i)) :=
by
  exact she_horizon_exponential_data_core β μ hμ k lam

end KPZHorizon

end
