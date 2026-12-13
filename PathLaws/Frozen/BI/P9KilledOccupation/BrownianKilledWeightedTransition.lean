-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.KilledOccupation

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem brownian_killed_weighted_transition
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (a s : ℝ≥0) (v : Ioi (0 : ℝ))
    (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (g : C(ℝ≥0, ℝ) → ℝ≥0∞)
    (hg : Measurable[brownianNaturalFiltration s] g) :
    (∫⁻ w in killedSurvivalEvent a (s + v.1.toNNReal),
      g w * f (varianceTwoPathEval a (s + v.1.toNNReal) w) ∂W.toMeasure) =
      ∫⁻ w in killedSurvivalEvent a s,
        g w * (∫⁻ b : ℝ in Ioi 0, f b * ENNReal.ofReal
          (killedHalfLineDensity v
            (varianceTwoPathEval a s w).toNNReal b)) ∂W.toMeasure :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.brownian_killed_weighted_transition_provider W hW a s v f hf g hg
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
