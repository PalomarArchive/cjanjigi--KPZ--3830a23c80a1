-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.IBP.ApproximateStein

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology Convolution

namespace KPZInvariance

theorem steinCoefficient_integrable (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (f : SpatialTestFunction) :
    (∀ x : ℝ, Integrable (fun y => φ.covariance ε y * f.1 (x - y))) ∧
    Integrable (fun x => f.1 x * (φ.covariance ε ⋆ f.1) x) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.steinCoefficient_integrable_provider φ ε f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
