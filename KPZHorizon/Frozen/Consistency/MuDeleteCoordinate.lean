-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import KPZHorizon.Frozen.FiniteLaw.OrderedDrifts
public import KPZHorizon.Frozen.FiniteLaw.IsMu
public import KPZHorizon.Frozen.Consistency.DeleteCoordinate
public import KPZHorizon.Frozen.Consistency.DeleteDrifts
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
import KPZHorizon.ConsistencyLaw

@[expose] public section

open MeasureTheory PathLaws.Queues

namespace KPZHorizon

theorem mu_delete_coordinate (β : PositiveTemperature) {n : ℕ}
    (lam : OrderedDrifts (n + 1)) (μ : Measure (Fin (n + 1) → PinnedPath))
    (hμ : is_mu β lam μ) (i : Fin (n + 1)) :
    is_mu β (deleteDrifts lam i) (Measure.map (deleteCoordinate i) μ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.mu_delete_coordinate_provider β lam μ hμ i
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end

-- FROZEN_ANCHOR_SUFFIX_END
