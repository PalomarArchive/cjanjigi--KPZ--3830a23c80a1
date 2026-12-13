-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.IBP.ApproximateStein

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology Convolution

namespace KPZInvariance

theorem matched_covariance_cancellation (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (T : ℝ≥0)
    (X₁ X₂ : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    forcingCovarianceIntegral φ ε T X₁ X₂ -
        φ.covariancePrimitive ε (X₂ ⟨T, T.2, le_rfl⟩ - X₁ ⟨T, T.2, le_rfl⟩) =
      -φ.covariancePrimitive ε (X₂ ⟨0, le_rfl, T.2⟩ - X₁ ⟨0, le_rfl, T.2⟩) -
        pathFunctionalJ φ ε (pathDifference X₁ X₂) ⟨0, T.2⟩ ⟨⟨T, le_rfl⟩, T.2⟩ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.matched_covariance_cancellation_provider φ ε T X₁ X₂
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
