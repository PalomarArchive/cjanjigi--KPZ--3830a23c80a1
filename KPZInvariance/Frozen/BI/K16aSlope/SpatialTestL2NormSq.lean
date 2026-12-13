-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Invariance.Slope

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem spatialTestL2_norm_sq (f : SpatialTestFunction) :
    Integrable (fun x => f.1 x ^ 2) (volume : Measure ℝ) ∧
      ‖spatialTestL2 f‖ ^ 2 = ∫ x, f.1 x ^ 2 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.spatialTestL2_norm_sq_provider f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
