-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Operators.SpatialConvolution

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Convolution Topology ENNReal ContDiff

namespace GaussianAnalysis.RealMollifier

theorem convolveSpatialL2_integral {S : Type*} [MeasurableSpace S] (μ : Measure S) [SigmaFinite μ] (φ : RealMollifier) (n : ℕ) (ε : {a : ℝ // 0 < a})
    (f : Lp ℝ 2 (μ.prod (volume : Measure (Fin n → ℝ)))) :
    Integrable (fun v : Fin n → ℝ =>
      (∏ i, φ.rescale ε (v i)) • productL2Translation μ n v f) ∧
    φ.convolveSpatialL2 μ n ε f =
      (∫ v : Fin n → ℝ, (∏ i, φ.rescale ε (v i)) •
        productL2Translation μ n v f) ∧
    (∀ᵐ q : S × (Fin n → ℝ) ∂μ.prod volume,
      Integrable (fun v : Fin n → ℝ =>
        (∏ i, φ.rescale ε (v i)) * f (q.1, q.2 - v)) ∧
      φ.convolveSpatialL2 μ n ε f q =
        ∫ v : Fin n → ℝ, (∏ i, φ.rescale ε (v i)) * f (q.1, q.2 - v)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.RealMollifier.convolveSpatialL2_integral_provider μ φ n ε f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.RealMollifier

end
-- FROZEN_ANCHOR_SUFFIX_END
