-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Invariance.PinnedHeight

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem slopePairing_mollifiedIntervalSpatialTest
    (φ : GaussianAnalysis.RealMollifier) (δ : {d : ℝ // 0 < d})
    (a : ℝ) (u : PositiveProfile) :
    (∀ b : ℝ, Integrable (fun v => φ.rescale δ v * Real.log (u.1 (b - v)))) ∧
    Integrable (fun x => deriv (mollifiedIntervalSpatialTest φ δ a).1 x *
      Real.log (u.1 x)) ∧
    slopePairing (mollifiedIntervalSpatialTest φ δ a) u =
      (∫ v, φ.rescale δ v * Real.log (u.1 (a - v))) -
      (∫ v, φ.rescale δ v * Real.log (u.1 (-v))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.slopePairing_mollifiedIntervalSpatialTest_provider φ δ a u
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
