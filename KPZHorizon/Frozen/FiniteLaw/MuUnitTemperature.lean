-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.QueueScaling.UnitTemperature
public import PathLaws.Frozen.KH.QueueScaling.TTransformPaths
public import KPZHorizon.Frozen.FiniteLaw.OrderedDrifts
public import KPZHorizon.Frozen.FiniteLaw.IsMu
public import KPZHorizon.Frozen.FiniteLaw.UnitTemperatureDrifts
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import KPZHorizon.FiniteLaw

@[expose] public section

open MeasureTheory PathLaws.Queues

namespace KPZHorizon

theorem mu_unit_temperature (β : PositiveTemperature) {n : ℕ} (lam : OrderedDrifts n)
    (μ μ₁ : Measure (Fin n → PinnedPath)) (hμ : is_mu β lam μ)
    (hμ₁ : is_mu unitTemperature (unitTemperatureDrifts β lam) μ₁) :
    μ = Measure.map (tTransformPaths β 0) μ₁ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.mu_unit_temperature_provider β lam μ μ₁ hμ hμ₁
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end

-- FROZEN_ANCHOR_SUFFIX_END
