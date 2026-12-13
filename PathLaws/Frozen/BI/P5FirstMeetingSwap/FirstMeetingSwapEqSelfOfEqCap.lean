-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.FirstMeetingSwap

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws

theorem firstMeetingSwap_eq_self_of_eq_cap (T : ℝ≥0)
    (w : Fin 2 → C(Set.Iic T, ℝ)) (hcap : firstMeetingTime T w = T) :
    firstMeetingSwap T w = w :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.firstMeetingSwap_eq_self_of_eq_cap_provider T w hcap
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
