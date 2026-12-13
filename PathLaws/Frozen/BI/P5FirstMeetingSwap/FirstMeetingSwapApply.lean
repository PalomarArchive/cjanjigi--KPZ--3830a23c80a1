-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.FirstMeetingSwap

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws

theorem firstMeetingSwap_apply (T : ℝ≥0) (w : Fin 2 → C(Set.Iic T, ℝ))
    (i : Fin 2) (u : Set.Iic T) :
    firstMeetingSwap T w i u =
      if u.1 ≤ firstMeetingTime T w then w i u
      else w (Equiv.swap (0 : Fin 2) 1 i) u :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.firstMeetingSwap_apply_provider T w i u
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
