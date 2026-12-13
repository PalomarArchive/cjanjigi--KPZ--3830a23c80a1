-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Mollifier.Real

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Convolution Topology ENNReal ContDiff

namespace GaussianAnalysis.RealMollifier

theorem derivative_bounds (φ : RealMollifier) (n : ℕ) :
    ∃ Cφ CR : ℝ, 0 ≤ Cφ ∧ 0 ≤ CR ∧
      ∀ (δ : {a : ℝ // 0 < a}) (x : ℝ),
        |iteratedDeriv n (φ.rescale δ) x| ≤
          ((δ : ℝ)⁻¹) ^ (n + 1) * Cφ ∧
        |iteratedDeriv n (φ.covariance δ) x| ≤
          ((δ : ℝ)⁻¹) ^ (n + 1) * CR :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.RealMollifier.derivative_bounds_provider φ n
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.RealMollifier

end
-- FROZEN_ANCHOR_SUFFIX_END
