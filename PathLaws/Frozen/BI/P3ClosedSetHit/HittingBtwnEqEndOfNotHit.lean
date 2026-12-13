-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Markov.ClosedSetHit

@[expose] public section

open MeasureTheory Set
open scoped Classical NNReal

namespace PathLaws

theorem hittingBtwn_eq_end_of_not_hit {Ω : Type*} {E : Type*}
    (X : ℝ≥0 → Ω → E) (S : Set E) (T : ℝ≥0) (ω : Ω)
    (hno : ω ∉ hitBy X S T) :
    hittingBtwn X S 0 T ω = T :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.hittingBtwn_eq_end_of_not_hit_provider X S T ω hno
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
