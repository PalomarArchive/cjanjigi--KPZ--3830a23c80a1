-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.StateSpace.Slice

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

theorem continuous_injective_cicmSliceInclusion :
    Continuous cicmSliceInclusion ∧ Function.Injective cicmSliceInclusion :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.continuous_injective_cicmSliceInclusion_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
