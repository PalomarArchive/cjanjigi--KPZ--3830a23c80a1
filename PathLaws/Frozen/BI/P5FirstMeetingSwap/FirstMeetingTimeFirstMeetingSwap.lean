-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.FirstMeetingSwap

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws

theorem firstMeetingTime_firstMeetingSwap (T : ℝ≥0)
    (w : Fin 2 → C(Set.Iic T, ℝ)) :
    firstMeetingTime T (firstMeetingSwap T w) = firstMeetingTime T w :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.firstMeetingTime_firstMeetingSwap_provider T w
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
