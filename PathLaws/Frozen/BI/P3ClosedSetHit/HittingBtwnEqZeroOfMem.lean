-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Markov.ClosedSetHit

@[expose] public section

open MeasureTheory Set
open scoped Classical NNReal

namespace PathLaws

theorem hittingBtwn_eq_zero_of_mem {Ω : Type*} {E : Type*}
    (X : ℝ≥0 → Ω → E) (S : Set E) (T : ℝ≥0) (ω : Ω)
    (hzero : X 0 ω ∈ S) :
    hittingBtwn X S 0 T ω = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.hittingBtwn_eq_zero_of_mem_provider X S T ω hzero
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
