-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Markov.ClosedSetHit

@[expose] public section

open MeasureTheory Set
open scoped Classical NNReal

namespace PathLaws

theorem hittingBtwn_coe_eq_min_hittingAfter {Ω : Type*} {E : Type*}
    (X : ℝ≥0 → Ω → E) (S : Set E) (T : ℝ≥0) (ω : Ω) :
    ((hittingBtwn X S 0 T ω : ℝ≥0) : WithTop ℝ≥0) =
      min (T : WithTop ℝ≥0) (hittingAfter X S 0 ω) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.hittingBtwn_coe_eq_min_hittingAfter_provider X S T ω
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
