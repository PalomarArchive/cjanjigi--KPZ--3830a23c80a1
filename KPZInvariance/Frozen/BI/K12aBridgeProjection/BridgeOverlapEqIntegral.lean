-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Moments.BridgeProjection

@[expose] public section

open MeasureTheory ProbabilityTheory Set InnerProductSpace
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem bridgeOverlap_eq_integral (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (X Y : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    IntervalIntegrable (fun v => φ.covariance ε
      (X.IccExtend T.2 v - Y.IccExtend T.2 v)) volume 0 T ∧
    bridgeOverlap φ ε s T X Y =
      ∫ v in (0 : ℝ)..(T : ℝ), φ.covariance ε
        (X.IccExtend T.2 v - Y.IccExtend T.2 v) ∧
    0 ≤ bridgeOverlap φ ε s T X Y :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.bridgeOverlap_eq_integral_provider φ ε s T X Y
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
