-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Concentration.PositiveMixture

@[expose] public section

open MeasureTheory ProbabilityTheory InnerProductSpace Filter TopologicalSpace
open scoped Topology ContDiff

universe u v

namespace GaussianAnalysis

theorem ae_pos_and_integral_negative_rpow_le_of_ae_tendsto
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (z : ℕ → Ω → ℝ) (Z : Ω → ℝ) (hZ : Measurable Z)
    (hpos : ∀ n, ∀ᵐ η ∂P, 0 < z n η)
    (hlim : ∀ᵐ η ∂P, Tendsto (fun n => z n η) atTop (𝓝 (Z η)))
    (p C : ℝ) (hp : 0 < p)
    (hint : ∀ n, Integrable (fun η => z n η ^ (-p)) P)
    (hbound : ∀ n, (∫ η, z n η ^ (-p) ∂P) ≤ C) :
    (∀ᵐ η ∂P, 0 < Z η) ∧
    Integrable (fun η => Z η ^ (-p)) P ∧
    (∫ η, Z η ^ (-p) ∂P) ≤ C :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.ae_pos_and_integral_negative_rpow_le_of_ae_tendsto_provider P z Z hZ hpos hlim p C hp hint hbound
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
