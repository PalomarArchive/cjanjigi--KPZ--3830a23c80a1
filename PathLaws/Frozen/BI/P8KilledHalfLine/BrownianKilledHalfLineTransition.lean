-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.KilledHalfLine

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Convolution

theorem brownian_killedHalfLine_transition
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (v : Ioi (0 : ℝ)) (a : ℝ≥0)
    (A : Set ℝ) (hA : MeasurableSet A) :
    IntegrableOn (killedHalfLineDensity v a) A volume ∧
      W.toMeasure (survivalEndpointEvent v a A) =
        ENNReal.ofReal (∫ b in A, killedHalfLineDensity v a b) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.brownian_killedHalfLine_transition_provider W hW v a A hA
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
