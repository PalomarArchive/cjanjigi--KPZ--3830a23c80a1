-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.HasLeftSlope
public import KPZHorizon.Frozen.StateSpace.YSpaceReal
public import KPZHorizon.Frozen.FiniteLaw.OrderedDrifts
public import KPZHorizon.Frozen.FiniteLaw.IsNu
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import KPZHorizon.FiniteLaw

@[expose] public section

open MeasureTheory PathLaws.Queues

namespace KPZHorizon

theorem nu_supported {n : ℕ} (lam : OrderedDrifts n)
    (ν : Measure (Fin n → PinnedPath)) (hν : is_nu lam ν) :
    (∀ᵐ Y ∂ν, ∀ i : Fin n, has_left_slope (Y i) (lam.1 i)) ∧
      ν (ySpaceReal n) = 1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.nu_supported_provider lam ν hν
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end

-- FROZEN_ANCHOR_SUFFIX_END
