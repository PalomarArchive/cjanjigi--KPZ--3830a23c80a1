-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.QueueDomainCondition
public import PathLaws.Frozen.KH.Queues.QueueIntegrals
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
import PathLaws.Queues.Basic

@[expose] public section


namespace PathLaws.Queues

theorem queue_integrals_of_domain (β : PositiveTemperature) (B Y : PinnedPath)
    (h : queue_domain B Y) : queue_integrals β B Y :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Queues.queue_integrals_of_domain_provider β B Y h
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Queues

end
-- FROZEN_ANCHOR_SUFFIX_END
