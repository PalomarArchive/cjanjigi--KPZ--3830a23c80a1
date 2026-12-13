-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Mollifier.Real

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Convolution Topology ENNReal ContDiff

namespace GaussianAnalysis.RealMollifier

theorem convolution_exists (φ : RealMollifier) (ε : {a : ℝ // 0 < a}) :
    ConvolutionExists φ.toFun φ.toFun
      (ContinuousLinearMap.lsmul ℝ ℝ) volume ∧
    ConvolutionExists (φ.rescale ε) (φ.rescale ε)
      (ContinuousLinearMap.lsmul ℝ ℝ) volume ∧
    ∀ y : ℝ, ConvolutionExists (φ.rescale ε) (orientedInterval y)
      (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.RealMollifier.convolution_exists_provider φ ε
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.RealMollifier

end
-- FROZEN_ANCHOR_SUFFIX_END
