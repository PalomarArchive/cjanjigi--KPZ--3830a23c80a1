-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
import PathLaws.Probability.ScalarLaws

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace PathLaws

theorem gammaMeasure_ae_pos (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    ∀ᵐ g ∂gammaMeasure a r, 0 < g :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.gammaMeasure_ae_pos_provider a r ha hr
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
