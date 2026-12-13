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

open MeasureTheory PathLaws.Queues

namespace KPZHorizon

theorem multiline_update_measurable
    (β : PositiveTemperature) (n : ℕ) (hn : 0 < n) (a : ℝ) :
    ∃ F : {p : PinnedPath × (Fin n → PinnedPath) //
        has_left_slope p.1 a ∧ p.2 ∈ ySpaceAbove n a} →
        (Fin (n + 1) → PinnedPath) × (Fin n → PinnedPath),
      Measurable F ∧
        ∀ p, is_multiline_update β p.1.1 p.1.2 (F p).1 (F p).2 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.multiline_update_measurable_provider β n hn a
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end

-- FROZEN_ANCHOR_SUFFIX_END
