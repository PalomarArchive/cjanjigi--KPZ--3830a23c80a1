-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Markov.ClosedSetHit

@[expose] public section

open MeasureTheory Set
open scoped Classical NNReal

namespace PathLaws

theorem hittingBtwn_le_iff_of_isClosed {Ω : Type*} {E : Type*} [MetricSpace E]
    (X : ℝ≥0 → Ω → E) (S : Set E) (T v : ℝ≥0) (ω : Ω)
    (hS : IsClosed S)
    (hX : Continuous (fun u => X u ω))
    (hv : v < T) :
    hittingBtwn X S 0 T ω ≤ v ↔
      ω ∈ hitBy X S v :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.hittingBtwn_le_iff_of_isClosed_provider X S T v ω hS hX hv
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
