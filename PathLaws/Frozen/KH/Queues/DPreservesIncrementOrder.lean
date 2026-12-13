-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.IncrementLe
public import PathLaws.Frozen.KH.Queues.IncrementLt
public import PathLaws.Frozen.KH.Queues.HasLeftSlope
public import PathLaws.Frozen.KH.Queues.QueueInput
public import PathLaws.Frozen.KH.Queues.D
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
import PathLaws.Queues.Basic

@[expose] public section


namespace PathLaws.Queues

theorem d_preserves_increment_order (β : PositiveTemperature) (B Y Y' : PinnedPath)
    (a b b' : ℝ) (hB : has_left_slope B a) (hY : has_left_slope Y b)
    (hY' : has_left_slope Y' b') (hab : a < b) (hab' : a < b')
    (hYY' : increment_le Y Y') :
    ∃ p p' : QueueInput β, p.1 = (B, Y) ∧ p'.1 = (B, Y') ∧
      increment_lt B (d β p) ∧ increment_le (d β p) (d β p') ∧
      (increment_lt Y Y' → increment_lt (d β p) (d β p')) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Queues.d_preserves_increment_order_provider β B Y Y' a b b' hB hY hY' hab hab' hYY'
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Queues

end
-- FROZEN_ANCHOR_SUFFIX_END
