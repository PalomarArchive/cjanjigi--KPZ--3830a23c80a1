-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Operators.SpatialConvolution

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Convolution Topology ENNReal ContDiff

namespace GaussianAnalysis.RealMollifier

theorem convolveCoordinateL2_linear_contraction {S : Type*} [MeasurableSpace S] (μ : Measure S) [SigmaFinite μ] (φ : RealMollifier) (n : ℕ)
    (ε : {a : ℝ // 0 < a}) (i : Fin n) :
    (∀ f g, φ.convolveCoordinateL2 μ n ε i (f + g) =
      φ.convolveCoordinateL2 μ n ε i f + φ.convolveCoordinateL2 μ n ε i g) ∧
    (∀ (c : ℝ) f, φ.convolveCoordinateL2 μ n ε i (c • f) =
      c • φ.convolveCoordinateL2 μ n ε i f) ∧
    (∀ f, ‖φ.convolveCoordinateL2 μ n ε i f‖ ≤ ‖f‖) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.RealMollifier.convolveCoordinateL2_linear_contraction_provider μ φ n ε i
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.RealMollifier

end
-- FROZEN_ANCHOR_SUFFIX_END
