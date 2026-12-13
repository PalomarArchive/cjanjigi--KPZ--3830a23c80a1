-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Mollifier.Real

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Convolution Topology ENNReal ContDiff

namespace GaussianAnalysis.RealMollifier

theorem covariancePrimitive_properties (φ : RealMollifier) (ε : {a : ℝ // 0 < a}) :
    (∀ d, IntervalIntegrable (φ.covariance ε) volume 0 d) ∧
    ContDiff ℝ ∞ (φ.covariancePrimitive ε) ∧
    Function.Odd (φ.covariancePrimitive ε) ∧
    (∀ d, HasDerivAt (φ.covariancePrimitive ε) (φ.covariance ε d) d) ∧
    (∀ d, |φ.covariancePrimitive ε d| ≤ 1 / 2) ∧
    Function.Odd (deriv (φ.covariance ε)) ∧
    deriv (φ.covariance ε) 0 = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.RealMollifier.covariancePrimitive_properties_provider φ ε
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.RealMollifier

end
-- FROZEN_ANCHOR_SUFFIX_END
