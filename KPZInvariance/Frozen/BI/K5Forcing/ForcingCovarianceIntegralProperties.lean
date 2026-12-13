-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.IBP.ForcingAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

theorem forcing_covariance_integral_properties (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (T : ℝ≥0) :
    Continuous (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) ×
      C(Icc (0 : ℝ) (T : ℝ), ℝ) => forcingCovarianceIntegral φ ε T q.1 q.2) ∧
    ∃ M : ℝ, 0 ≤ M ∧ (∀ z, |deriv (φ.covariance ε) z| ≤ M) ∧
      ∀ X₁ X₂ : C(Icc (0 : ℝ) (T : ℝ), ℝ),
        |forcingCovarianceIntegral φ ε T X₁ X₂| ≤ (T : ℝ) * M ∧
        forcingCovarianceIntegral φ ε T X₂ X₁ =
          -forcingCovarianceIntegral φ ε T X₁ X₂ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.forcing_covariance_integral_properties_provider φ ε T
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
