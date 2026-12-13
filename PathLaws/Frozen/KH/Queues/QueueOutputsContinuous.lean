-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.QueueInput
public import PathLaws.Frozen.KH.Queues.Q
public import PathLaws.Frozen.KH.Queues.D
public import PathLaws.Frozen.KH.Queues.R
import PathLaws.Queues.Basic

@[expose] public section


namespace PathLaws.Queues

theorem queue_outputs_continuous (β : PositiveTemperature) (p : QueueInput β) :
    Continuous (q β p) ∧ Continuous (d β p) ∧ Continuous (r β p) ∧
      d β p 0 = 0 ∧ r β p 0 = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Queues.queue_outputs_continuous_provider β p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Queues

end
-- FROZEN_ANCHOR_SUFFIX_END
