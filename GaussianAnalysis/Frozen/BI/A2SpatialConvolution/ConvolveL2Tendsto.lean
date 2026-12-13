-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Operators.SpatialConvolutionAux

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Convolution Topology ENNReal ContDiff

namespace GaussianAnalysis.RealMollifier

theorem convolveL2_tendsto (φ : RealMollifier) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    Tendsto (fun ε : {a : ℝ // 0 < a} => φ.convolveL2 ε f)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 f) ∧
    Tendsto (fun ε : {a : ℝ // 0 < a} =>
      φ.convolveL2 ε (φ.convolveL2 ε f))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 f) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.RealMollifier.convolveL2_tendsto_provider φ f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.RealMollifier

end
-- FROZEN_ANCHOR_SUFFIX_END
