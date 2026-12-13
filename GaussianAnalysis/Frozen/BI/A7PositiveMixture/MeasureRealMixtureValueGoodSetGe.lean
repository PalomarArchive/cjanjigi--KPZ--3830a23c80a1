-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Concentration.PositiveMixture

@[expose] public section

open MeasureTheory ProbabilityTheory InnerProductSpace Filter TopologicalSpace
open scoped Topology ContDiff

universe u v

namespace GaussianAnalysis

theorem measureReal_mixtureValueGoodSet_ge
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (z : Ω → ℝ) (hz : Measurable z) (hnonneg : ∀ᵐ η ∂P, 0 ≤ z η)
    (hint : Integrable z P) (hsq : Integrable (fun η => z η ^ 2) P)
    (hmean : (∫ η, z η ∂P) = 1)
    (C2 : ℝ) (hC2 : 0 < C2) (hsecond : (∫ η, z η ^ 2 ∂P) ≤ C2) :
    1 / (4 * C2) ≤ P.real (mixtureValueGoodSet z) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.measureReal_mixtureValueGoodSet_ge_provider P z hz hnonneg hint hsq hmean C2 hC2 hsecond
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
