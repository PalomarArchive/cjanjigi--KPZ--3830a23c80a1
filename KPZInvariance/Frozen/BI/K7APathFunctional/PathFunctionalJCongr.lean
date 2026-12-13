-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Cancellation.PathFunctional

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem pathFunctionalJ_congr (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) {T : ℝ≥0} (D E : C(Iic T, ℝ))
    (a : Iic T) (b : {v : Iic T // a ≤ v})
    (hDE : ∀ v ∈ Icc a b.1, D v = E v) :
    pathFunctionalJ φ ε D a b = pathFunctionalJ φ ε E a b :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.pathFunctionalJ_congr_provider φ ε D E a b hDE
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
