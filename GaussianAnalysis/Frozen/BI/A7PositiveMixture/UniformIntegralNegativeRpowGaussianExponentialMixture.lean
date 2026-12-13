-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Concentration.PositiveMixture

@[expose] public section

open MeasureTheory ProbabilityTheory InnerProductSpace Filter TopologicalSpace
open scoped Topology ContDiff

universe u v

namespace GaussianAnalysis

theorem uniform_integral_negative_rpow_gaussianExponentialMixture
    (C2 Cgrad p : ℝ) (hC2 : 0 < C2) (hCgrad : 0 ≤ Cgrad) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (E : Type u)
        [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E]
        (A : Type v) [MeasurableSpace A]
        (ν : Measure A) [IsProbabilityMeasure ν]
        (k : A → E), Measurable k →
        ∀ (R : ℝ), 0 ≤ R → (∀ a, ‖k a‖ ≤ R) →
        ∀ (z : E → ℝ), IsGaussianExponentialMixture ν k z →
        Integrable (fun b => z b ^ 2) (stdGaussian E) →
        (∫ b, z b ^ 2 ∂stdGaussian E) ≤ C2 →
        Integrable (fun b => ‖gradient z b‖ ^ 2) (stdGaussian E) →
        (∫ b, ‖gradient z b‖ ^ 2 ∂stdGaussian E) ≤ Cgrad →
        Integrable (fun b => z b ^ (-p)) (stdGaussian E) ∧
        (∫ b, z b ^ (-p) ∂stdGaussian E) ≤ C :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.uniform_integral_negative_rpow_gaussianExponentialMixture_provider C2 Cgrad p hC2 hCgrad hp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
