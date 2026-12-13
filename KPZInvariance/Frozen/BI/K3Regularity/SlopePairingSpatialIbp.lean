-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Mollified.Regularity

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

theorem slopePairing_spatial_ibp (f : SpatialTestFunction) (z : PositiveProfile)
    (hz : ContDiff ℝ 1 z.1) :
    Integrable (fun x => deriv f.1 x * Real.log (z.1 x)) ∧
    Integrable (fun x => f.1 x * deriv (fun y => Real.log (z.1 y)) x) ∧
    slopePairing f z = ∫ x, f.1 x * deriv (fun y => Real.log (z.1 y)) x :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.slopePairing_spatial_ibp_provider f z hz
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
