-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.StateSpace.Slice

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

theorem isClosed_cicmSlice :
    @IsClosed ↥GreensCDRP.cicm GreensCDRP.cicmTopology {u | u.1 0 = 1} :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.isClosed_cicmSlice_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
