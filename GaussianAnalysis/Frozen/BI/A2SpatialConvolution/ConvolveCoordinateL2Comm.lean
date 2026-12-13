-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Operators.SpatialConvolution

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Convolution Topology ENNReal ContDiff

namespace GaussianAnalysis.RealMollifier

theorem convolveCoordinateL2_comm {S : Type*} [MeasurableSpace S] (μ : Measure S) [SigmaFinite μ] (φ : RealMollifier) (n : ℕ)
    (ε δ : {a : ℝ // 0 < a}) (i j : Fin n) (hij : i ≠ j)
    (f : Lp ℝ 2 (μ.prod (volume : Measure (Fin n → ℝ)))) :
    φ.convolveCoordinateL2 μ n ε i (φ.convolveCoordinateL2 μ n δ j f) =
      φ.convolveCoordinateL2 μ n δ j (φ.convolveCoordinateL2 μ n ε i f) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.RealMollifier.convolveCoordinateL2_comm_provider μ φ n ε δ i j hij f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.RealMollifier

end
-- FROZEN_ANCHOR_SUFFIX_END
