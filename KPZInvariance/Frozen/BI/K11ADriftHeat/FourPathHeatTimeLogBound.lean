-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.FourPath.DriftHeatAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem fourPath_heat_time_log_bound (T : ℝ≥0) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : {a : ℝ // 0 < a}, (ε : ℝ) ≤ 1 →
      ∀ q : ℝ≥0, q ≤ T →
        IntegrableOn (fun v : ℝ =>
          (1 / Real.sqrt v) * min (1 / Real.sqrt v) (ε : ℝ)⁻¹)
          (Ioc 0 (q : ℝ)) ∧
        (∫ v : ℝ in Ioc 0 (q : ℝ),
          (1 / Real.sqrt v) * min (1 / Real.sqrt v) (ε : ℝ)⁻¹) ≤
          C * (1 + |Real.log (ε : ℝ)|) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.fourPath_heat_time_log_bound_provider T hT
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
