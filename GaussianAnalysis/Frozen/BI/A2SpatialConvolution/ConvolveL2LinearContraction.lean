-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Operators.SpatialConvolutionAux

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Convolution Topology ENNReal ContDiff

namespace GaussianAnalysis.RealMollifier

theorem convolveL2_linear_contraction (φ : RealMollifier) (ε : {a : ℝ // 0 < a}) :
    (∀ f g, φ.convolveL2 ε (f + g) =
      φ.convolveL2 ε f + φ.convolveL2 ε g) ∧
    (∀ (c : ℝ) f, φ.convolveL2 ε (c • f) = c • φ.convolveL2 ε f) ∧
    (∀ f, ‖φ.convolveL2 ε f‖ ≤ ‖f‖) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.RealMollifier.convolveL2_linear_contraction_provider φ ε
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.RealMollifier

end
-- FROZEN_ANCHOR_SUFFIX_END
