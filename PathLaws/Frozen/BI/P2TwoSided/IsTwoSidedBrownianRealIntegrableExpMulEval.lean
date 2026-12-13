-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.TwoSided

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws

theorem IsTwoSidedBrownianReal.integrable_exp_mul_eval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : Ω → C(ℝ, ℝ)}
    (hB : IsTwoSidedBrownianReal B P) (p x : ℝ) :
    Integrable (fun ω => Real.exp (p * B ω x)) P ∧
      (∫ ω, Real.exp (p * B ω x) ∂P) =
        Real.exp (p ^ 2 * |x| / 2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.IsTwoSidedBrownianReal.integrable_exp_mul_eval_provider hB p x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
