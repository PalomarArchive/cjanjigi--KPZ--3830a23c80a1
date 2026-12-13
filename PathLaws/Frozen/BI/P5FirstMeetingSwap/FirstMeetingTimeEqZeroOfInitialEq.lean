-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.FirstMeetingSwap

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws

theorem firstMeetingTime_eq_zero_of_initial_eq (T : ℝ≥0)
    (w : Fin 2 → C(Set.Iic T, ℝ))
    (hstart : w 0 ⟨0, T.2⟩ = w 1 ⟨0, T.2⟩) :
    firstMeetingTime T w = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.firstMeetingTime_eq_zero_of_initial_eq_provider T w hstart
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
