-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Operators.SpatialConvolution

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Convolution Topology ENNReal ContDiff

namespace GaussianAnalysis.RealMollifier

theorem convolveSpatialL2_linear_contraction {S : Type*} [MeasurableSpace S] (μ : Measure S) [SigmaFinite μ] (φ : RealMollifier) (n : ℕ) (ε : {a : ℝ // 0 < a}) :
    (∀ f g, φ.convolveSpatialL2 μ n ε (f + g) =
      φ.convolveSpatialL2 μ n ε f + φ.convolveSpatialL2 μ n ε g) ∧
    (∀ (c : ℝ) f, φ.convolveSpatialL2 μ n ε (c • f) =
      c • φ.convolveSpatialL2 μ n ε f) ∧
    (∀ f, ‖φ.convolveSpatialL2 μ n ε f‖ ≤ ‖f‖) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.RealMollifier.convolveSpatialL2_linear_contraction_provider μ φ n ε
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.RealMollifier

end
-- FROZEN_ANCHOR_SUFFIX_END
