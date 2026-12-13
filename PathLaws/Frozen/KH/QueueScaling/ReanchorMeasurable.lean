-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.QueueScaling.ReanchorPinned
public import PathLaws.Frozen.KH.QueueScaling.ReanchorPaths
public import PathLaws.Queues.Scaling

@[expose] public section

open MeasureTheory

namespace PathLaws.Queues

theorem reanchor_measurable (a : ℝ) (n : ℕ) :
    Measurable (reanchorPinned a) ∧ Measurable (reanchorPaths a (n := n)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Queues.reanchor_measurable_provider a n
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Queues

end

-- FROZEN_ANCHOR_SUFFIX_END
