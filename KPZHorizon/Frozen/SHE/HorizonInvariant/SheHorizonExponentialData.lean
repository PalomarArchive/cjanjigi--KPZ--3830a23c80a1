-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.Horizon.IsKpzHorizonLaw
public import KPZHorizon.Frozen.SemiDiscrete.HorizonExpProjection
public import KPZHorizon.Frozen.OCY.BoundaryLimit.BoundaryMeanGrowth
public import GreensCDRP.Frozen.SHE.SheInitialData
import KPZHorizon.Provider.SHE.HorizonInvariant.SheHorizonExponentialData

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open PathLaws.Queues

namespace KPZHorizon

theorem she_horizon_exponential_data (β : PositiveTemperature)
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
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.she_horizon_exponential_data_provider β μ hμ k lam
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
