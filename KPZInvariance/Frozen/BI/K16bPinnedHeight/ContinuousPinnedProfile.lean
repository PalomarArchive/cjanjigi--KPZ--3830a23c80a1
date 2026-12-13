-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Invariance.PinnedHeight

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem continuous_pinnedProfile :
    Continuous pinnedProfile ∧ Measurable pinnedProfile :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.continuous_pinnedProfile_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
