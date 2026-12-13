-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.FiniteLaw.OrderedDrifts
public import KPZHorizon.Frozen.HighTemperatureLimit.BrownianAffineProfiles
public import KPZHorizon.Frozen.HighTemperatureLimit.HorizonRescaledProfiles
public import KPZHorizon.Frozen.Horizon.HorizonPath
public import KPZHorizon.Frozen.Horizon.IsKpzHorizonLaw
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Order.Cadlag
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import PathLaws.Frozen.KH.Cadlag.CoordinateMeasurableSpace
public import PathLaws.Frozen.KH.Queues.PositiveTemperature
import KPZHorizon.HighTemperatureLimit

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology PathLaws.Queues

namespace KPZHorizon

theorem horizon_rescaled_high_temperature_limit (β : PositiveTemperature) (α : ℝ)
    {k : ℕ} (lam : OrderedDrifts k)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ)
    (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : PathLaws.IsTwoSidedBrownianReal (fun B => B) W) :
    Tendsto (fun γ : PositiveTemperature =>
      ProbabilityMeasure.map (⟨μ, hμ.1⟩ : ProbabilityMeasure HorizonPath)
        (horizonRescaledProfiles γ α lam))
      (Filter.comap (Subtype.val : PositiveTemperature → ℝ) (𝓝[>] (0 : ℝ)))
      (𝓝 (W.map (brownianAffineProfiles lam))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.horizon_rescaled_high_temperature_limit_provider β α lam μ hμ W hW
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
