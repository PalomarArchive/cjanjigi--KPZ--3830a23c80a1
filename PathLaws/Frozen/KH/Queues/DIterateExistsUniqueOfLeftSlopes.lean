-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.HasLeftSlope
public import PathLaws.Frozen.KH.Queues.IsDIterate
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
import PathLaws.Queues.Basic

@[expose] public section


namespace PathLaws.Queues

theorem d_iterate_exists_unique_of_left_slopes (β : PositiveTemperature) (n : ℕ)
    (Y : Fin (n + 1) → PinnedPath) (a : Fin (n + 1) → ℝ)
    (hY : ∀ i, has_left_slope (Y i) (a i)) (ha : StrictMono a) :
    (∃! η : PinnedPath, is_d_iterate β n Y η) ∧
      ∀ η : PinnedPath, is_d_iterate β n Y η → has_left_slope η (a (Fin.last n)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Queues.d_iterate_exists_unique_of_left_slopes_provider β n Y a hY ha
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Queues

end
-- FROZEN_ANCHOR_SUFFIX_END
