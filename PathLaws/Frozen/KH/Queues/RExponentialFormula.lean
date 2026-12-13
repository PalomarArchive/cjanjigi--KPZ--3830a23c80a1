-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.QueueInput
public import PathLaws.Frozen.KH.Queues.QueueWeightIntegral
public import PathLaws.Frozen.KH.Queues.R
import PathLaws.Queues.Basic

@[expose] public section


namespace PathLaws.Queues

theorem r_exponential_formula (β : PositiveTemperature) (p : QueueInput β) (y : ℝ) :
    Real.exp (β.1 * r β p y) = Real.exp (β.1 * p.1.2 y) *
      queueWeightIntegral β p 0 / queueWeightIntegral β p y :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Queues.r_exponential_formula_provider β p y
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Queues

end
-- FROZEN_ANCHOR_SUFFIX_END
