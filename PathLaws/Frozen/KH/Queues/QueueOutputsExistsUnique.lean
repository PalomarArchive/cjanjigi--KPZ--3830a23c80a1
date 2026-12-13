-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.QueueDomainCondition
public import PathLaws.Frozen.KH.Queues.IsQ
public import PathLaws.Frozen.KH.Queues.IsD
public import PathLaws.Frozen.KH.Queues.IsR
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
import PathLaws.Queues.Basic

@[expose] public section


namespace PathLaws.Queues

theorem queue_outputs_exists_unique (β : PositiveTemperature) (B Y : PinnedPath)
    (h : queue_domain B Y) :
    (∃! Q : C(ℝ, ℝ), is_q β B Y Q) ∧
      (∃! D : PinnedPath, is_d β B Y D) ∧ (∃! R : PinnedPath, is_r β B Y R) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Queues.queue_outputs_exists_unique_provider β B Y h
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Queues

end
-- FROZEN_ANCHOR_SUFFIX_END
