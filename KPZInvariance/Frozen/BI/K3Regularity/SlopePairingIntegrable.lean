-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Mollified.Regularity

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

theorem slopePairing_integrable (f : SpatialTestFunction) (z : PositiveProfile) :
    Integrable (fun x => deriv f.1 x * Real.log (z.1 x)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.slopePairing_integrable_provider f z
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
