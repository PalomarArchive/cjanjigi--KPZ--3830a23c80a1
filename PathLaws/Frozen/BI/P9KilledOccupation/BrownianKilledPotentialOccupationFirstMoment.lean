-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.KilledOccupationAux

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem brownian_killedPotentialOccupation_first_moment
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (V : ℝ → ℝ≥0) (hV : Measurable V)
    (hmoment : IntegrableOn (fun b : ℝ => b * (V b : ℝ)) (Ioi 0) volume)
    (a : ℝ≥0) :
    IntegrableOn
        (fun b : ℝ => halfLineGreenKernel a b.toNNReal * (V b : ℝ))
        (Ioi 0) volume ∧
      (∫⁻ w, killedPotentialOccupation V a w ∂W.toMeasure) =
        ENNReal.ofReal (∫ b : ℝ in Ioi 0,
          halfLineGreenKernel a b.toNNReal * (V b : ℝ)) ∧
      (∫⁻ w, killedPotentialOccupation V a w ∂W.toMeasure) ≤
        ENNReal.ofReal (∫ b : ℝ in Ioi 0, b * (V b : ℝ)) ∧
      (∀ᵐ w ∂W.toMeasure,
        IntegrableOn (fun v : ℝ =>
            (V (varianceTwoPathEval a v.toNNReal w) : ℝ))
          {v | 0 < v ∧ (v.toNNReal : WithTop ℝ≥0) < firstZeroTime a w} volume ∧
        killedPotentialOccupation V a w ≠ ⊤) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.brownian_killedPotentialOccupation_first_moment_provider W hW V hV hmoment a
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
