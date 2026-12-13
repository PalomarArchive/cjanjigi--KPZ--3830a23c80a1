-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.TwoSided

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws

theorem IsTwoSidedBrownianReal.reanchor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : Ω → C(ℝ, ℝ)}
    (hB : IsTwoSidedBrownianReal B P) (a : ℝ) :
    IsTwoSidedBrownianReal (fun ω => reanchorPath a (B ω)) P ∧
      IdentDistrib (fun ω => reanchorPath a (B ω)) B P P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.IsTwoSidedBrownianReal.reanchor_provider hB a
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
