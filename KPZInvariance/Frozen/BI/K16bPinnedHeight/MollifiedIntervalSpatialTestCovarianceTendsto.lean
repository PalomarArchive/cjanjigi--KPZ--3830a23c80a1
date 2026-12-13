-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Invariance.PinnedHeight

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem mollifiedIntervalSpatialTest_covariance_tendsto
    (φ : GaussianAnalysis.RealMollifier) (a b : ℝ) :
    (∀ δ : {d : ℝ // 0 < d},
      Integrable (fun x => (mollifiedIntervalSpatialTest φ δ a).1 x *
        (mollifiedIntervalSpatialTest φ δ b).1 x) (volume : Measure ℝ) ∧
      (∫ x, (mollifiedIntervalSpatialTest φ δ a).1 x *
        (mollifiedIntervalSpatialTest φ δ b).1 x) =
        inner ℝ (φ.intervalTest δ a) (φ.intervalTest δ b)) ∧
    Tendsto (fun δ : {d : ℝ // 0 < d} => φ.intervalTest δ a)
      (comap Subtype.val (𝓝[>] (0 : ℝ)))
      (𝓝 (GaussianAnalysis.orientedIntervalTest a)) ∧
    Tendsto (fun δ : {d : ℝ // 0 < d} =>
      inner ℝ (φ.intervalTest δ a) (φ.intervalTest δ b))
      (comap Subtype.val (𝓝[>] (0 : ℝ)))
      (𝓝 (inner ℝ (GaussianAnalysis.orientedIntervalTest a)
        (GaussianAnalysis.orientedIntervalTest b))) ∧
    inner ℝ (GaussianAnalysis.orientedIntervalTest a)
      (GaussianAnalysis.orientedIntervalTest b) =
        PathLaws.twoSidedBrownianCovariance a b :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.mollifiedIntervalSpatialTest_covariance_tendsto_provider φ a b
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
