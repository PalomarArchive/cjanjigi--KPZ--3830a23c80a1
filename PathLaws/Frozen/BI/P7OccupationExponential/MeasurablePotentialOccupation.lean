-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.OccupationExponential.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws

theorem measurable_potentialOccupation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {E : Type*} [MeasurableSpace E] {T : ℝ≥0}
    (V : E → ℝ≥0) (hV : Measurable V)
    (X : Iic T → Ω → E)
    (hX : Measurable (fun p : Iic T × Ω => X p.1 p.2)) (α : ℝ≥0) :
    Measurable (fun ω => potentialOccupation V (fun u => X u ω)) ∧
      Measurable (fun ω =>
        potentialOccupationExponential α V (fun u => X u ω)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.measurable_potentialOccupation_provider V hV X hX α
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
