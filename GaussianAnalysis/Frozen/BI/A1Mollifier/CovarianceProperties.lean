-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Mollifier.Real

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Convolution Topology ENNReal ContDiff

namespace GaussianAnalysis.RealMollifier

theorem covariance_properties (φ : RealMollifier) (ε : {a : ℝ // 0 < a}) :
    ContDiff ℝ ∞ (φ.covariance ε) ∧
    Function.Even (φ.covariance ε) ∧
    (∀ x, 0 ≤ φ.covariance ε x) ∧
    tsupport (φ.covariance ε) ⊆
      Icc (-(2 * φ.radius * (ε : ℝ))) (2 * φ.radius * (ε : ℝ)) ∧
    Integrable (φ.covariance ε) ∧
    (∫ x, φ.covariance ε x) = 1 ∧
    0 < φ.covariance ε 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.RealMollifier.covariance_properties_provider φ ε
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.RealMollifier

end
-- FROZEN_ANCHOR_SUFFIX_END
