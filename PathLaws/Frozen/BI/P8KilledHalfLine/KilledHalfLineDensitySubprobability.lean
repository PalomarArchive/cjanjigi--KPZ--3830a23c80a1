-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.KilledHalfLine

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Convolution

theorem killedHalfLineDensity_subprobability
    (v : Ioi (0 : ℝ)) (a : ℝ≥0) :
    (∀ b : ℝ, 0 ≤ killedHalfLineDensity v a b) ∧
      Integrable (killedHalfLineDensity v a) volume ∧
      (∫ b : ℝ, killedHalfLineDensity v a b) ≤ 1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.killedHalfLineDensity_subprobability_provider v a
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
