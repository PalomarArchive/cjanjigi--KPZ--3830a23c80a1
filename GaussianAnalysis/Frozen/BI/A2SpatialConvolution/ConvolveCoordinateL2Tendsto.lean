-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Operators.SpatialConvolution

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Convolution Topology ENNReal ContDiff

namespace GaussianAnalysis.RealMollifier

theorem convolveCoordinateL2_tendsto {S : Type*} [MeasurableSpace S] (μ : Measure S) [SigmaFinite μ] (φ : RealMollifier) (n : ℕ) (i : Fin n)
    (f : Lp ℝ 2 (μ.prod (volume : Measure (Fin n → ℝ)))) :
    Tendsto (fun ε : {a : ℝ // 0 < a} => φ.convolveCoordinateL2 μ n ε i f)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 f) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.RealMollifier.convolveCoordinateL2_tendsto_provider μ φ n i f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.RealMollifier

end
-- FROZEN_ANCHOR_SUFFIX_END
