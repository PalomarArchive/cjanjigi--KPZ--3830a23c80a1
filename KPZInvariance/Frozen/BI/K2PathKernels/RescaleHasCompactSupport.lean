-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Mollified.PathKernelsBase

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem rescale_hasCompactSupport (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) : HasCompactSupport (φ.rescale ε) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.rescale_hasCompactSupport_provider φ ε
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
