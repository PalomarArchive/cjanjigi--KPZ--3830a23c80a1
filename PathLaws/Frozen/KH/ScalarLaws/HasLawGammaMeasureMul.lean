-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
import PathLaws.Probability.ScalarLaws

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace PathLaws

theorem hasLaw_gammaMeasure_mul
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : Ω → ℝ) (a r c : ℝ) (ha : 0 < a) (hr : 0 < r) (hc : 0 < c)
    (hG : HasLaw G (gammaMeasure a r) P) :
    HasLaw (fun ω => c * G ω) (gammaMeasure a (r / c)) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.hasLaw_gammaMeasure_mul_provider P G a r c ha hr hc hG
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
