-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.ProductStrongMarkov

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal

namespace PathLaws

theorem cappedDyadicCeil_properties (T : ℝ≥0) :
    (∀ n : ℕ, (cappedDyadicCeil T n '' Set.Iic T).Finite) ∧
    (∀ (n : ℕ) (r : ℝ≥0), r ≤ T →
      r ≤ cappedDyadicCeil T n r ∧ cappedDyadicCeil T n r ≤ T) ∧
    (∀ r : ℝ≥0, r ≤ T → Antitone (fun n => cappedDyadicCeil T n r)) ∧
    (∀ r : ℝ≥0, r ≤ T →
      Tendsto (fun n => cappedDyadicCeil T n r) atTop (𝓝 r)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.cappedDyadicCeil_properties_provider T
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
