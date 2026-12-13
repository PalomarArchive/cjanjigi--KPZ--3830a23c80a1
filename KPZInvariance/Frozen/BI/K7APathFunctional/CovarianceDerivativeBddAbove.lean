-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Cancellation.PathFunctional

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem covarianceDerivative_bddAbove (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) :
    BddAbove (Set.range (fun z => |deriv (φ.covariance ε) z|)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.covarianceDerivative_bddAbove_provider φ ε
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
