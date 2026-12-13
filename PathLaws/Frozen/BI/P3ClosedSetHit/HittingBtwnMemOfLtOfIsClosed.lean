-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Markov.ClosedSetHit

@[expose] public section

open MeasureTheory Set
open scoped Classical NNReal

namespace PathLaws

theorem hittingBtwn_mem_of_lt_of_isClosed {Ω : Type*} {E : Type*} [MetricSpace E]
    (X : ℝ≥0 → Ω → E) (S : Set E) (T : ℝ≥0) (ω : Ω)
    (hS : IsClosed S)
    (hX : Continuous (fun v => X v ω))
    (hlt : hittingBtwn X S 0 T ω < T) :
    X (hittingBtwn X S 0 T ω) ω ∈ S :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.hittingBtwn_mem_of_lt_of_isClosed_provider X S T ω hS hX hlt
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
