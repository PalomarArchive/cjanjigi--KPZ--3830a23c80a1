-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Mollifier.Real

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Convolution Topology ENNReal ContDiff

namespace GaussianAnalysis.RealMollifier

theorem covariance_scaling (φ : RealMollifier) (ε : {a : ℝ // 0 < a}) :
    MemLp (φ.toFun ⋆ φ.toFun) ∞ volume ∧
    MemLp (φ.covariance ε) ∞ volume ∧
    (∀ x, φ.covariance ε x =
      (ε : ℝ)⁻¹ * (φ.toFun ⋆ φ.toFun) (x / (ε : ℝ))) ∧
    (eLpNorm (φ.covariance ε) ∞ volume).toReal =
      (ε : ℝ)⁻¹ * (eLpNorm (φ.toFun ⋆ φ.toFun) ∞ volume).toReal :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.RealMollifier.covariance_scaling_provider φ ε
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.RealMollifier

end
-- FROZEN_ANCHOR_SUFFIX_END
