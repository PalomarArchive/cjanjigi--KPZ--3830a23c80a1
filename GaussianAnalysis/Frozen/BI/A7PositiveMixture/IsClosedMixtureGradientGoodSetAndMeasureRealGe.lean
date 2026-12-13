-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Concentration.PositiveMixture

@[expose] public section

open MeasureTheory ProbabilityTheory InnerProductSpace Filter TopologicalSpace
open scoped Topology ContDiff

universe u v

namespace GaussianAnalysis

theorem isClosed_mixtureGradientGoodSet_and_measureReal_ge
    {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (z : E → ℝ) (hz : ContDiff ℝ 1 z) (hnonneg : ∀ b, 0 ≤ z b)
    (hint : Integrable z (stdGaussian E))
    (hsq : Integrable (fun b => z b ^ 2) (stdGaussian E))
    (hgrad : Integrable (fun b => ‖gradient z b‖ ^ 2) (stdGaussian E))
    (hmean : (∫ b, z b ∂stdGaussian E) = 1)
    (C2 Cgrad b0 : ℝ) (hC2 : 0 < C2) (hb0 : 0 < b0)
    (hsecond : (∫ b, z b ^ 2 ∂stdGaussian E) ≤ C2)
    (hgradient : (∫ b, ‖gradient z b‖ ^ 2 ∂stdGaussian E) ≤ Cgrad)
    (hbudget : Cgrad / b0 ^ 2 ≤ 1 / (8 * C2)) :
    IsClosed (mixtureGradientGoodSet z b0) ∧
    1 / (8 * C2) ≤ (stdGaussian E).real (mixtureGradientGoodSet z b0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.isClosed_mixtureGradientGoodSet_and_measureReal_ge_provider z hz hnonneg hint hsq hgrad hmean C2 Cgrad b0 hC2 hb0 hsecond hgradient hbudget
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
