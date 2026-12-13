-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import KPZHorizon.Frozen.FiniteLaw.OrderedDrifts
public import KPZHorizon.Frozen.FiniteLaw.IsMu
public import KPZHorizon.Frozen.Consistency.PathSubvector
public import KPZHorizon.Frozen.Consistency.SubvectorDrifts
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
import KPZHorizon.ConsistencyLaw

@[expose] public section

open MeasureTheory PathLaws.Queues

namespace KPZHorizon

theorem mu_subvector (β : PositiveTemperature) {n k : ℕ} (lam : OrderedDrifts n)
    (μ : Measure (Fin n → PinnedPath)) (hμ : is_mu β lam μ) (ι : Fin k ↪o Fin n) :
    is_mu β (subvectorDrifts lam ι) (Measure.map (pathSubvector ι) μ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.mu_subvector_provider β lam μ hμ ι
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end

-- FROZEN_ANCHOR_SUFFIX_END
