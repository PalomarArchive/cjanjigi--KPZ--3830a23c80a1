-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import KPZHorizon.Frozen.FiniteLaw.OrderedDrifts
public import KPZHorizon.Frozen.FiniteLaw.IsMu
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import KPZHorizon.FiniteLaw

@[expose] public section

open MeasureTheory PathLaws.Queues

namespace KPZHorizon

theorem mu_exists_unique (β : PositiveTemperature) (n : ℕ) (lam : OrderedDrifts n) :
    ∃! μ : Measure (Fin n → PinnedPath), is_mu β lam μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.mu_exists_unique_provider β n lam
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end

-- FROZEN_ANCHOR_SUFFIX_END
