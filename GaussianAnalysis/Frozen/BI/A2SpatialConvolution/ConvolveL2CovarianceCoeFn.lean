-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Operators.SpatialConvolution

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Convolution Topology ENNReal ContDiff

namespace GaussianAnalysis.RealMollifier

theorem convolveL2_covariance_coeFn (φ : RealMollifier) (ε : {a : ℝ // 0 < a})
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ConvolutionExists (φ.rescale ε) (φ.rescale ε)
      (ContinuousLinearMap.lsmul ℝ ℝ) volume ∧
    (∀ x : ℝ, Integrable (fun v : ℝ => φ.covariance ε v * f (x - v))) ∧
    (φ.convolveL2 ε (φ.convolveL2 ε f) : ℝ → ℝ) =ᵐ[volume]
      (φ.covariance ε ⋆ (f : ℝ → ℝ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.RealMollifier.convolveL2_covariance_coeFn_provider φ ε f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.RealMollifier

end
-- FROZEN_ANCHOR_SUFFIX_END
