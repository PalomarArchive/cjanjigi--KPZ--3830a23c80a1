-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Invariance.PinnedHeight

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem initialProfile_pinnedHeight (u : PositiveProfile) :
    initialProfile (pinnedHeight u) 0 = (pinnedProfile u).1 ∧
      pinnedHeight u 0 = 0 ∧ (pinnedProfile u).1 0 = 1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.initialProfile_pinnedHeight_provider u
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
