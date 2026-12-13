-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.FirstMeetingSwap

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws

theorem firstMeetingSwap_difference (T : ℝ≥0)
    (w : Fin 2 → C(Set.Iic T, ℝ)) (u : Set.Iic T) :
    firstMeetingSwap T w 1 u - firstMeetingSwap T w 0 u =
      if u.1 ≤ firstMeetingTime T w then w 1 u - w 0 u
      else -(w 1 u - w 0 u) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.firstMeetingSwap_difference_provider T w u
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
