-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Operators.SpatialConvolutionAux

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Convolution Topology ENNReal ContDiff

namespace GaussianAnalysis

theorem productL2Translation_properties {S : Type*} [MeasurableSpace S] (μ : Measure S) [SigmaFinite μ] (n : ℕ)
    (f : Lp ℝ 2 (μ.prod (volume : Measure (Fin n → ℝ)))) :
    (∀ v, (productL2Translation μ n v f : S × (Fin n → ℝ) → ℝ)
      =ᵐ[μ.prod volume] fun q => f (q.1, q.2 - v)) ∧
    Continuous (fun v : Fin n → ℝ => productL2Translation μ n v f) ∧
    productL2Translation μ n 0 f = f ∧
    (∀ u v, productL2Translation μ n u (productL2Translation μ n v f) =
      productL2Translation μ n (u + v) f) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.productL2Translation_properties_provider μ n f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
