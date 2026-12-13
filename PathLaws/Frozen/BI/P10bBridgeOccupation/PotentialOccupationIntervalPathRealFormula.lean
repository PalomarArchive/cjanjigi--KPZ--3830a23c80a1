-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.BridgeOccupation

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem potentialOccupation_intervalPath_real_formula
    {T : ℝ≥0} (V : ℝ → ℝ≥0) (hV : Measurable V)
    (X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) :
    (potentialOccupation V (intervalPathOnNonnegTime X) ≠ ⊤ ↔
      Integrable (fun v => (V (X v) : ℝ))
        ((volume : Measure ℝ).comap
          (fun v : Set.Icc (0 : ℝ) (T : ℝ) => (v : ℝ)))) ∧
    (potentialOccupation V (intervalPathOnNonnegTime X) ≠ ⊤ →
      Integrable (fun v => (V (X v) : ℝ))
        ((volume : Measure ℝ).comap
          (fun v : Set.Icc (0 : ℝ) (T : ℝ) => (v : ℝ))) ∧
      potentialOccupation V (intervalPathOnNonnegTime X) =
        ENNReal.ofReal (∫ v, (V (X v) : ℝ)
          ∂((volume : Measure ℝ).comap
            (fun v : Set.Icc (0 : ℝ) (T : ℝ) => (v : ℝ)))) ∧
      ∀ α : ℝ≥0,
        potentialOccupationExponential α V (intervalPathOnNonnegTime X) =
          ENNReal.ofReal (Real.exp ((α : ℝ) * ∫ v, (V (X v) : ℝ)
            ∂((volume : Measure ℝ).comap
              (fun v : Set.Icc (0 : ℝ) (T : ℝ) => (v : ℝ)))))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.potentialOccupation_intervalPath_real_formula_provider V hV X
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
