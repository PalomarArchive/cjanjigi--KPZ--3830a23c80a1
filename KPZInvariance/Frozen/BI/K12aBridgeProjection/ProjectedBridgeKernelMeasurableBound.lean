-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Moments.BridgeProjection

@[expose] public section

open MeasureTheory ProbabilityTheory Set InnerProductSpace
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem projectedBridgeKernel_measurable_bound (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (K : Submodule ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ)))) [FiniteDimensional ℝ K] :
    Measurable (projectedBridgeKernel φ ε s T K) ∧
    ∀ X, ‖projectedBridgeKernel φ ε s T K X‖ ≤
      Real.sqrt ((T : ℝ) * φ.covariance ε 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.projectedBridgeKernel_measurable_bound_provider φ ε s T K
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
