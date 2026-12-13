-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.FeynmanKacStoppedProductSpecified

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

theorem stoppedDriftFunctional_integrable {T : ℝ≥0}
    (r : {f : ℝ → ℝ // ContDiff ℝ 2 f}) (d u : C(Iic T, ℝ))
    (σ : Iic T) (τ : {v : Iic T // σ ≤ v}) :
    Integrable (fun v : Iic T => deriv r.1 (d v) * u v)
      ((occupationTimeMeasure T).restrict {v | σ < v ∧ v ≤ τ.1}) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.stoppedDriftFunctional_integrable_provider r d u σ τ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
