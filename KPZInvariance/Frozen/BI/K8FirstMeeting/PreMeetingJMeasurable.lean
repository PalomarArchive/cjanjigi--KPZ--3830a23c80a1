-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Cancellation.FirstMeetingAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem preMeetingJ_measurable (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (T : ℝ≥0) :
    Measurable (preMeetingJ φ ε (T := T)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.preMeetingJ_measurable_provider φ ε T
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
