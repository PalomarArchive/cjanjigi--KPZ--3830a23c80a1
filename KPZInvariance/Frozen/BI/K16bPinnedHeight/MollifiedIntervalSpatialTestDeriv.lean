-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Invariance.PinnedHeight

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem mollifiedIntervalSpatialTest_deriv
    (φ : GaussianAnalysis.RealMollifier) (δ : {d : ℝ // 0 < d})
    (a x : ℝ) :
    deriv (mollifiedIntervalSpatialTest φ δ a).1 x =
      φ.rescale δ x - φ.rescale δ (x - a) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.mollifiedIntervalSpatialTest_deriv_provider φ δ a x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
