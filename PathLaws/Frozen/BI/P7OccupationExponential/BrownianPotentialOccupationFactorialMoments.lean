-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.OccupationExponential.FactorialMoment

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws

theorem brownian_potentialOccupation_factorial_moments {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ≥0} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Iic T → Ω → EuclideanSpace ℝ (Fin 1)}
    (hB : IsBrownianVectorOn ℱ
      ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) T B P)
    (V : ℝ → ℝ≥0) (hV : Measurable V)
    (hmass : (∫⁻ y : ℝ, (V y : ℝ≥0∞)) = 1) (d : ℝ) (n : ℕ) :
    (∀ᵐ ω ∂P,
      potentialOccupation V (fun u => d + B u ω 0) ^ n =
        (n.factorial : ℝ≥0∞) *
          orderedPotentialOccupation V (fun u => d + B u ω 0) n) ∧
    (∫⁻ ω, orderedPotentialOccupation V (fun u => d + B u ω 0) n ∂P) ≤
      ENNReal.ofReal (Real.sqrt ((T : ℝ) / Real.pi)) ^ n ∧
    (∫⁻ ω, potentialOccupation V (fun u => d + B u ω 0) ^ n ∂P) ≤
      (n.factorial : ℝ≥0∞) *
        ENNReal.ofReal (Real.sqrt ((T : ℝ) / Real.pi)) ^ n :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.brownian_potentialOccupation_factorial_moments_provider hB V hV hmass d n
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
