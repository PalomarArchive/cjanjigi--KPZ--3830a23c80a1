-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.KilledOccupation

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem brownian_killedPotentialOccupation_factorial_moments
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (V : ℝ → ℝ≥0) (hV : Measurable V)
    (hmoment : IntegrableOn (fun b : ℝ => b * (V b : ℝ)) (Ioi 0) volume)
    (a : ℝ≥0) (n : ℕ) :
    (∀ w, killedPotentialOccupation V a w ^ n =
      (n.factorial : ℝ≥0∞) * orderedKilledPotentialOccupation V a w n) ∧
      (∀ᵐ w ∂W.toMeasure, killedPotentialOccupation V a w ≠ ⊤) ∧
      (∫⁻ w, killedPotentialOccupation V a w ^ n ∂W.toMeasure) ≤
        (n.factorial : ℝ≥0∞) *
          ENNReal.ofReal (∫ b : ℝ in Ioi 0, b * (V b : ℝ)) ^ n ∧
      Integrable (fun w => (killedPotentialOccupation V a w).toReal ^ n)
        W.toMeasure ∧
      (∫ w, (killedPotentialOccupation V a w).toReal ^ n ∂W.toMeasure) ≤
        (n.factorial : ℝ) * (∫ b : ℝ in Ioi 0, b * (V b : ℝ)) ^ n :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.brownian_killedPotentialOccupation_factorial_moments_provider W hW V hV hmoment a n
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
