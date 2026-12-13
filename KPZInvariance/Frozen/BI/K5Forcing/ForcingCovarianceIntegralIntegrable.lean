-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.IBP.ForcingAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

theorem forcingCovarianceIntegral_integrable (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (T : ℝ≥0)
    (X₁ X₂ : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    IntervalIntegrable (fun v => deriv (φ.covariance ε)
      (X₂.IccExtend T.2 v - X₁.IccExtend T.2 v)) volume 0 T :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.forcingCovarianceIntegral_integrable_provider φ ε T X₁ X₂
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
