-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.ProductStrongMarkov

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal

namespace PathLaws

theorem measurable_brownianVectorIncrementPathOn_stopping {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ℝ≥0) (τ : (ι → C(ℝ≥0, ℝ)) → ℝ≥0)
    (hτ : IsStoppingTime (brownianVectorNaturalFiltration (ι := ι))
      (fun w => (τ w : WithTop ℝ≥0))) :
    Measurable (fun w => brownianVectorIncrementPathOn L (τ w) w) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.measurable_brownianVectorIncrementPathOn_stopping_provider L τ hτ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
