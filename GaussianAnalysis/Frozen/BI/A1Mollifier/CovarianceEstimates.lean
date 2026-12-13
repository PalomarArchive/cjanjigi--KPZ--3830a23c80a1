-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Mollifier.Real

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Convolution Topology ENNReal ContDiff

namespace GaussianAnalysis.RealMollifier

theorem covariance_estimates (φ : RealMollifier) (ε : {a : ℝ // 0 < a}) :
    (∀ x, φ.covariance ε x ≤ φ.covariance ε 0 ∧
      φ.covariance ε x ^ 2 ≤
        φ.covariance ε 0 * φ.covariance ε x) ∧
    Integrable (fun b : ℝ => b * φ.covariance ε b)
      (volume.restrict (Ioi 0)) ∧
    (∫ b in Ioi 0, b * φ.covariance ε b) ≤
      2 * φ.radius * (ε : ℝ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.RealMollifier.covariance_estimates_provider φ ε
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.RealMollifier

end
-- FROZEN_ANCHOR_SUFFIX_END
