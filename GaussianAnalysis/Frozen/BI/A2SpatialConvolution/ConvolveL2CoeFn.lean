-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Operators.SpatialConvolutionAux

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Convolution Topology ENNReal ContDiff

namespace GaussianAnalysis.RealMollifier

theorem convolveL2_coeFn (φ : RealMollifier) (ε : {a : ℝ // 0 < a})
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (∀ x : ℝ, Integrable (fun v : ℝ => φ.rescale ε v * f (x - v))) ∧
    (φ.convolveL2 ε f : ℝ → ℝ) =ᵐ[volume]
      (φ.rescale ε ⋆ (f : ℝ → ℝ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.RealMollifier.convolveL2_coeFn_provider φ ε f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.RealMollifier

end
-- FROZEN_ANCHOR_SUFFIX_END
