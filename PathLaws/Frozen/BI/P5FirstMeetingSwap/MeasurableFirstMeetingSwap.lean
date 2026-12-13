-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.FirstMeetingSwap

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws

theorem measurable_firstMeetingSwap (T : ℝ≥0) :
    Measurable (firstMeetingSwap T) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.measurable_firstMeetingSwap_provider T
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
