-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Cancellation.PathFunctional

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem pathFunctionalJ_measurable (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (T : ℝ≥0) :
    Measurable (fun z : C(Iic T, ℝ) × {p : Iic T × Iic T // p.1 ≤ p.2} =>
      pathFunctionalJ φ ε z.1 z.2.1.1 ⟨z.2.1.2, z.2.2⟩) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.pathFunctionalJ_measurable_provider φ ε T
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
