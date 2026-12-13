-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.FirstMeetingSwap

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws

theorem firstMeetingSwap_apply_of_initial_eq (T : ℝ≥0)
    (w : Fin 2 → C(Set.Iic T, ℝ))
    (hstart : w 0 ⟨0, T.2⟩ = w 1 ⟨0, T.2⟩) (i : Fin 2)
    (u : Set.Iic T) :
    firstMeetingSwap T w i u = w (Equiv.swap (0 : Fin 2) 1 i) u :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.firstMeetingSwap_apply_of_initial_eq_provider T w hstart i u
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
