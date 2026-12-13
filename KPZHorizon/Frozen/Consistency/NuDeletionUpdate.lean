-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import KPZHorizon.Frozen.StateSpace.YSpaceReal
public import KPZHorizon.Frozen.FiniteLaw.OrderedDrifts
public import KPZHorizon.Frozen.FiniteLaw.IsNu
public import KPZHorizon.Frozen.Consistency.DeleteDrifts
public import KPZHorizon.Frozen.Consistency.IsDeletionUpdate
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
import KPZHorizon.ConsistencyLaw

@[expose] public section

open MeasureTheory PathLaws.Queues

namespace KPZHorizon

theorem nu_deletion_update (β : PositiveTemperature) {n : ℕ}
    (lam : OrderedDrifts (n + 1)) (i : Fin (n + 1))
    (ν : Measure (ySpaceReal (n + 1)))
    (hν : is_nu lam (Measure.map Subtype.val ν)) :
    ∃ F : ySpaceReal (n + 1) → (Fin n → PinnedPath),
      Measurable F ∧ (∀ Y, is_deletion_update β i Y.1 (F Y)) ∧
        is_nu (deleteDrifts lam i) (Measure.map F ν) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.nu_deletion_update_provider β lam i ν hν
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end

-- FROZEN_ANCHOR_SUFFIX_END
