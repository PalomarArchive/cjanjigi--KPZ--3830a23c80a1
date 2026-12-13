-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.OccupationExponential.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws

theorem potentialOccupation_real_formula
    {E : Type*} [MeasurableSpace E] {T : ℝ≥0}
    (V : E → ℝ≥0) (hV : Measurable V)
    (X : Iic T → E) (hX : Measurable X) :
    (potentialOccupation V X ≠ ⊤ ↔
      Integrable (fun u => (V (X u) : ℝ)) (occupationTimeMeasure T)) ∧
    (potentialOccupation V X ≠ ⊤ →
      Integrable (fun u => (V (X u) : ℝ)) (occupationTimeMeasure T) ∧
      potentialOccupation V X =
        ENNReal.ofReal (∫ u, (V (X u) : ℝ) ∂occupationTimeMeasure T) ∧
      ∀ α : ℝ≥0,
        potentialOccupationExponential α V X =
          ENNReal.ofReal (Real.exp
            ((α : ℝ) * ∫ u, (V (X u) : ℝ) ∂occupationTimeMeasure T))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.potentialOccupation_real_formula_provider V hV X hX
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
