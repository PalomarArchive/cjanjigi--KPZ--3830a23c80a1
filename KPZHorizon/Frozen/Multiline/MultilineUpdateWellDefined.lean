-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.HasLeftSlope
public import KPZHorizon.Frozen.StateSpace.YSpaceAbove
public import KPZHorizon.Frozen.Multiline.IsMultilineUpdate
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import KPZHorizon.Multiline

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

theorem multiline_update_well_defined
    (β : PositiveTemperature) (n : ℕ) (hn : 0 < n) (a : ℝ)
    (B : PinnedPath) (Y : Fin n → PinnedPath)
    (hB : has_left_slope B a) (hY : Y ∈ ySpaceAbove n a) :
    (∃! out : (Fin (n + 1) → PinnedPath) × (Fin n → PinnedPath),
      is_multiline_update β B Y out.1 out.2) ∧
    ∀ (C : Fin (n + 1) → PinnedPath) (Ybar : Fin n → PinnedPath),
      is_multiline_update β B Y C Ybar →
        (∀ i, has_left_slope (C i) a) ∧ Ybar ∈ ySpaceAbove n a :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.multiline_update_well_defined_provider β n hn a B Y hB hY
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end

-- FROZEN_ANCHOR_SUFFIX_END
