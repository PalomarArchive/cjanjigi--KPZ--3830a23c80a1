-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.ProductStrongMarkov

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal

namespace PathLaws

theorem isStoppingTime_cappedDyadicCeil {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (n : ℕ) :
    IsStoppingTime ℱ
      (fun ω => (cappedDyadicCeil T n (τ ω) : WithTop ℝ≥0)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.isStoppingTime_cappedDyadicCeil_provider ℱ τ hτ T n
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
