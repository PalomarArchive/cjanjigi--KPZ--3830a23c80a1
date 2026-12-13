-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Invariance.PinnedHeight

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem continuous_initialProfile_zero :
    Continuous (fun H : C(ℝ, ℝ) => initialProfile H 0) ∧
      Measurable (fun H : C(ℝ, ℝ) => initialProfile H 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.continuous_initialProfile_zero_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
