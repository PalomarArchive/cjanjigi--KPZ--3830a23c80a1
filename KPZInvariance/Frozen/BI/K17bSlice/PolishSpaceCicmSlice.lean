-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.StateSpace.Slice

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

theorem polishSpace_cicmSlice : PolishSpace CicmSlice :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.polishSpace_cicmSlice_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
