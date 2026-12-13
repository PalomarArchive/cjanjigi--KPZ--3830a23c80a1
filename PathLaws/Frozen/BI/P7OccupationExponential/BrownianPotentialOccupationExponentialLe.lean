-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.OccupationExponential.ExponentialIntegrability

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws

theorem brownian_potentialOccupationExponential_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ≥0} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Iic T → Ω → EuclideanSpace ℝ (Fin 1)}
    (hB : IsBrownianVectorOn ℱ
      ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) T B P)
    (V : ℝ → ℝ≥0) (hV : Measurable V)
    (hmass : (∫⁻ y : ℝ, (V y : ℝ≥0∞)) = 1) (d : ℝ) (α : ℝ≥0) :
    (∀ᵐ ω ∂P,
      potentialOccupation V (fun u => d + B u ω 0) ≠ ⊤) ∧
    (∫⁻ ω, potentialOccupationExponential α V (fun u => d + B u ω 0) ∂P) ≤
      ENNReal.ofReal (occupationExponentialBound T α) ∧
    Integrable (fun ω => Real.exp
      ((α : ℝ) * (potentialOccupation V (fun u => d + B u ω 0)).toReal)) P ∧
    (∫ ω, Real.exp
      ((α : ℝ) * (potentialOccupation V (fun u => d + B u ω 0)).toReal) ∂P) ≤
      occupationExponentialBound T α :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.brownian_potentialOccupationExponential_le_provider hB V hV hmass d α
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
