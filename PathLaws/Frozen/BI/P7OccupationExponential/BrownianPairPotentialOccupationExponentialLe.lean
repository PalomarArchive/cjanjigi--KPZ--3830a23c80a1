-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.OccupationExponential.PairBound

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws

theorem brownian_pair_potentialOccupationExponential_le {Ω : Type*} {ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι] {T : ℝ≥0} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {Bv : Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ (1 : Matrix ι ι ℝ) T Bv P)
    (V : ℝ → ℝ≥0) (hV : Measurable V)
    (hmass : (∫⁻ y : ℝ, (V y : ℝ≥0∞)) = 1)
    (edges : Finset (ι × ι)) (hedges : ∀ e ∈ edges, e.1 ≠ e.2)
    (x : ι → ℝ) (α : ℝ≥0) :
    (∀ᵐ ω ∂P,
      Integrable
        (fun u => (pairOccupationPotential V edges (fun i => x i + Bv u ω i) : ℝ))
        (occupationTimeMeasure T) ∧
      potentialOccupation (pairOccupationPotential V edges)
        (fun u i => x i + Bv u ω i) ≠ ⊤) ∧
    (∫⁻ ω, potentialOccupationExponential α (pairOccupationPotential V edges)
      (fun u i => x i + Bv u ω i) ∂P) ≤
      ENNReal.ofReal (occupationExponentialBound T ((edges.card : ℝ≥0) * α)) ∧
    Integrable (fun ω => Real.exp ((α : ℝ) *
      (potentialOccupation (pairOccupationPotential V edges)
        (fun u i => x i + Bv u ω i)).toReal)) P ∧
    (∫ ω, Real.exp ((α : ℝ) *
      (potentialOccupation (pairOccupationPotential V edges)
        (fun u i => x i + Bv u ω i)).toReal) ∂P) ≤
      occupationExponentialBound T ((edges.card : ℝ≥0) * α) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.brownian_pair_potentialOccupationExponential_le_provider hB V hV hmass edges hedges x α
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
