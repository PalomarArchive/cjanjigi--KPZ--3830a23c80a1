-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Operators.SpatialConvolution

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Convolution Topology ENNReal ContDiff

namespace GaussianAnalysis.RealMollifier

theorem convolveCoordinateL2_coeFn {S : Type*} [MeasurableSpace S] (μ : Measure S) [SigmaFinite μ] (φ : RealMollifier) (n : ℕ) (ε : {a : ℝ // 0 < a}) (i : Fin n)
    (f : Lp ℝ 2 (μ.prod (volume : Measure (Fin n → ℝ)))) :
    ∀ᵐ q : S × (Fin n → ℝ) ∂μ.prod volume,
      Integrable (fun v : ℝ => φ.rescale ε v *
        f (q.1, q.2 - Pi.single i v)) ∧
      φ.convolveCoordinateL2 μ n ε i f q =
        ∫ v : ℝ, φ.rescale ε v * f (q.1, q.2 - Pi.single i v) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.RealMollifier.convolveCoordinateL2_coeFn_provider μ φ n ε i f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.RealMollifier

end
-- FROZEN_ANCHOR_SUFFIX_END
