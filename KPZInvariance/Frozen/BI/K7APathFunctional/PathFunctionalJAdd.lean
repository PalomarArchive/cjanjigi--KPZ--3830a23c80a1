-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Cancellation.PathFunctional

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem pathFunctionalJ_add (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) {T : ℝ≥0} (D : C(Iic T, ℝ))
    (a b c : Iic T) (hab : a ≤ b) (hbc : b ≤ c) :
    pathFunctionalJ φ ε D a ⟨c, hab.trans hbc⟩ =
      pathFunctionalJ φ ε D a ⟨b, hab⟩ + pathFunctionalJ φ ε D b ⟨c, hbc⟩ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.pathFunctionalJ_add_provider φ ε D a b c hab hbc
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
