-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Concentration.PositiveMixture

@[expose] public section

open MeasureTheory ProbabilityTheory InnerProductSpace Filter TopologicalSpace
open scoped Topology ContDiff

universe u v

namespace GaussianAnalysis

theorem exists_gaussianExponentialMixture_pos_contDiff_convexOn
    {E : Type u} {A : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SeparableSpace E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace A]
    (ν : Measure A) [IsProbabilityMeasure ν]
    (k : A → E) (hk : Measurable k)
    (R : ℝ) (hR : 0 ≤ R) (hbound : ∀ a, ‖k a‖ ≤ R) :
    ∃ z : E → ℝ,
      IsGaussianExponentialMixture ν k z ∧
      (∀ b, 0 < z b) ∧
      ContDiff ℝ ∞ z ∧
      ContDiff ℝ ∞ (fun b => Real.log (z b)) ∧
      ConvexOn ℝ Set.univ (fun b => Real.log (z b)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.exists_gaussianExponentialMixture_pos_contDiff_convexOn_provider ν k hk R hR hbound
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
