-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Invariance.PinnedHeight

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem slopePairing_mollifiedIntervalSpatialTest_tendsto
    (φ : GaussianAnalysis.RealMollifier) (u : PositiveProfile) (a : ℝ) :
    Tendsto (fun δ : {d : ℝ // 0 < d} =>
      slopePairing (mollifiedIntervalSpatialTest φ δ a) u)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (pinnedHeight u a)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.slopePairing_mollifiedIntervalSpatialTest_tendsto_provider φ u a
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
