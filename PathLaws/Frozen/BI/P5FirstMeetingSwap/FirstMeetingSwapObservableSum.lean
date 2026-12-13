-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.FirstMeetingSwap

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws

theorem firstMeetingSwap_observable_sum {E : Type*} [AddCommMonoid E]
    (T : ℝ≥0) (w : Fin 2 → C(Set.Iic T, ℝ))
    (f : Set.Iic T → ℝ → E) (u : Set.Iic T) :
    f u (firstMeetingSwap T w 0 u) + f u (firstMeetingSwap T w 1 u) =
      f u (w 0 u) + f u (w 1 u) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.firstMeetingSwap_observable_sum_provider T w f u
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
