-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.KilledOccupation

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem brownian_killedPotentialOccupation_eLpNorm_le
    (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ (W : ProbabilityMeasure C(ℝ≥0, ℝ)),
      IsBrownianReal (fun u w => w u) W.toMeasure →
      ∀ (V : ℝ → ℝ≥0), Measurable V →
      IntegrableOn (fun b : ℝ => b * (V b : ℝ)) (Ioi 0) volume →
      ∀ a : ℝ≥0,
        (∀ᵐ w ∂W.toMeasure, killedPotentialOccupation V a w ≠ ⊤) ∧
        MemLp (fun w => (killedPotentialOccupation V a w).toReal)
          (ENNReal.ofReal p) W.toMeasure ∧
        eLpNorm (fun w => (killedPotentialOccupation V a w).toReal)
            (ENNReal.ofReal p) W.toMeasure ≤
          ENNReal.ofReal ((C : ℝ) *
            ∫ b : ℝ in Ioi 0, b * (V b : ℝ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.brownian_killedPotentialOccupation_eLpNorm_le_provider p hp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
