-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Invariance.Slope

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem spatialTestL2_coeFn (f : SpatialTestFunction) :
    (spatialTestL2 f : ℝ → ℝ) =ᵐ[volume] f.1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.spatialTestL2_coeFn_provider f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
