-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.KilledHalfLine

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Convolution

theorem brownian_hit_zero_positive_endpoint
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (v : Ioi (0 : ℝ)) (a : ℝ≥0)
    (A : Set ℝ) (hA : MeasurableSet A) (hApos : A ⊆ Ioi 0) :
    W.toMeasure (hitZeroEndpointEvent v a A) =
      gaussianReal (-(a : ℝ)) (2 * v.1.toNNReal) A :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.brownian_hit_zero_positive_endpoint_provider W hW v a A hA hApos
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
