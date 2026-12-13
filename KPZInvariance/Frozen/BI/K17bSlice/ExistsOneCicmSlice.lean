-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.StateSpace.Slice

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

theorem exists_one_cicmSlice :
    ∃ u : CicmSlice, cicmSliceInclusion u = (1 : C(ℝ, ℝ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.exists_one_cicmSlice_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
