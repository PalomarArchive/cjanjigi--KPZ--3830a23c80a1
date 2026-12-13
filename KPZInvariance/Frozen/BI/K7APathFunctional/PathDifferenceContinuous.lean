-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Cancellation.PathFunctional

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem pathDifference_continuous (T : ℝ≥0) :
    Continuous (fun p : C(Icc (0 : ℝ) (T : ℝ), ℝ) ×
      C(Icc (0 : ℝ) (T : ℝ), ℝ) => pathDifference p.1 p.2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.pathDifference_continuous_provider T
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
