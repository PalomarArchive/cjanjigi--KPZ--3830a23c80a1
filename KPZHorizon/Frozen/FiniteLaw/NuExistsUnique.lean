-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PinnedPath
public import KPZHorizon.Frozen.FiniteLaw.OrderedDrifts
public import KPZHorizon.Frozen.FiniteLaw.IsNu
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import KPZHorizon.FiniteLaw

@[expose] public section

open MeasureTheory PathLaws.Queues

namespace KPZHorizon

theorem nu_exists_unique (n : ℕ) (lam : OrderedDrifts n) :
    ∃! ν : Measure (Fin n → PinnedPath), is_nu lam ν :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.nu_exists_unique_provider n lam
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end

-- FROZEN_ANCHOR_SUFFIX_END
