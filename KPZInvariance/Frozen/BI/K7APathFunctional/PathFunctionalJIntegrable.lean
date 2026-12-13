-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Cancellation.PathFunctional

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem pathFunctionalJ_integrable (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) {T : ℝ≥0} (D : C(Iic T, ℝ))
    (a : Iic T) (b : {v : Iic T // a ≤ v}) :
    Integrable (fun v : Iic T => deriv (φ.covariance ε) (D v))
      ((PathLaws.occupationTimeMeasure T).restrict (Ioc a b.1)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.pathFunctionalJ_integrable_provider φ ε D a b
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
