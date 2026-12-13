-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Concentration.PositiveMixture

@[expose] public section

open MeasureTheory ProbabilityTheory InnerProductSpace Filter TopologicalSpace
open scoped Topology ContDiff

universe u v

namespace GaussianAnalysis

theorem hasGradientAt_gaussianExponentialMixture
    {E : Type u} {A : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SeparableSpace E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace A]
    (ν : Measure A) [IsProbabilityMeasure ν]
    (k : A → E) (hk : Measurable k)
    (R : ℝ) (hR : 0 ≤ R) (hbound : ∀ a, ‖k a‖ ≤ R)
    (z : E → ℝ) (hz : IsGaussianExponentialMixture ν k z) (b : E) :
    Integrable (fun a =>
      wickExp (fun h x : E => inner ℝ h x) (k a) b • k a) ν ∧
    HasGradientAt z
      (∫ a, wickExp (fun h x : E => inner ℝ h x) (k a) b • k a ∂ν) b ∧
    gradient (fun x => Real.log (z x)) b = (z b)⁻¹ • gradient z b :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.hasGradientAt_gaussianExponentialMixture_provider ν k hk R hR hbound z hz b
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
