-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.QueueDomain
public import PathLaws.Frozen.KH.Queues.IsQ
public import PathLaws.Frozen.KH.Queues.IsD
public import PathLaws.Frozen.KH.Queues.IsR
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
import PathLaws.Queues.Basic

@[expose] public section

open MeasureTheory

namespace PathLaws.Queues

theorem queue_maps_measurable (β : PositiveTemperature) :
    ∃ (Q : QueueDomain → C(ℝ, ℝ)) (D R : QueueDomain → PinnedPath),
      (∀ p : QueueDomain, is_q β p.1.1 p.1.2 (Q p) ∧
        is_d β p.1.1 p.1.2 (D p) ∧ is_r β p.1.1 p.1.2 (R p)) ∧
      Measurable Q ∧ Measurable D ∧ Measurable R :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Queues.queue_maps_measurable_provider β
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Queues

end
-- FROZEN_ANCHOR_SUFFIX_END
