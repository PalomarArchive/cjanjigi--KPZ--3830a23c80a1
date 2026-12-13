-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.IBP.InitialSlope

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

theorem initialSlope_constant_endpoint_term
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (f : SpatialTestFunction) (w : ℝ) :
    Integrable (deriv f.1) ∧ (∫ x, deriv f.1 x) = 0 ∧
    Integrable (fun x => deriv f.1 x * φ.covariancePrimitive ε w) ∧
    (∫ x, deriv f.1 x * φ.covariancePrimitive ε w) = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.initialSlope_constant_endpoint_term_provider φ ε f w
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
