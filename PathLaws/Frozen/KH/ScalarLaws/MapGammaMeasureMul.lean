-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
import PathLaws.Probability.ScalarLaws

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace PathLaws

theorem map_gammaMeasure_mul (a r c : ℝ)
    (ha : 0 < a) (hr : 0 < r) (hc : 0 < c) :
    (gammaMeasure a r).map (fun g => c * g) = gammaMeasure a (r / c) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.map_gammaMeasure_mul_provider a r c ha hr hc
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
