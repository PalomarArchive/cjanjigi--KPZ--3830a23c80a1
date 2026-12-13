-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.IBP.InitialSlope

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

theorem initialSlope_normalization_cancellation
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (fun p : ℝ × ℝ => initialSlopeContraction φ ε p.1 p.1 -
      initialSlopeContraction φ ε p.1 p.2) (μ.prod μ) ∧
    (∫ p : ℝ × ℝ, initialSlopeContraction φ ε p.1 p.1 -
      initialSlopeContraction φ ε p.1 p.2 ∂μ.prod μ) = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.initialSlope_normalization_cancellation_provider φ ε μ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
