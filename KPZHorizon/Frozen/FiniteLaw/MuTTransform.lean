-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.QueueScaling.TemperatureProduct
public import PathLaws.Frozen.KH.QueueScaling.TTransformPaths
public import KPZHorizon.Frozen.FiniteLaw.OrderedDrifts
public import KPZHorizon.Frozen.FiniteLaw.IsMu
public import KPZHorizon.Frozen.FiniteLaw.TTransformDrifts
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import KPZHorizon.FiniteLaw

@[expose] public section

open MeasureTheory PathLaws.Queues

namespace KPZHorizon

theorem mu_tTransform (β γ : PositiveTemperature) (α : ℝ) {n : ℕ} (lam : OrderedDrifts n)
    (μ μ' : Measure (Fin n → PinnedPath)) (hμ : is_mu β lam μ)
    (hμ' : is_mu (temperatureProduct β γ) (tTransformDrifts γ α lam) μ') :
    Measure.map (tTransformPaths γ α) μ = μ' :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.mu_tTransform_provider β γ α lam μ μ' hμ hμ'
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end

-- FROZEN_ANCHOR_SUFFIX_END
