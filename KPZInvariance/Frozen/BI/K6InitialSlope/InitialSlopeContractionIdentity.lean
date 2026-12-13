-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.IBP.InitialSlope

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

theorem initialSlope_contraction (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (w z : ℝ) :
    IntervalIntegrable (fun a => φ.covariance ε (w - a)) volume 0 z ∧
    initialSlopeContraction φ ε w z =
      (∫ a in 0..z, φ.covariance ε (w - a)) ∧
    initialSlopeContraction φ ε w z =
      φ.covariancePrimitive ε w + φ.covariancePrimitive ε (z - w) ∧
    |initialSlopeContraction φ ε w z| ≤ 1 ∧
    initialSlopeContraction φ ε w w = φ.covariancePrimitive ε w ∧
    initialSlopeContraction φ ε w w - initialSlopeContraction φ ε w z =
      -φ.covariancePrimitive ε (z - w) ∧
    initialSlopeContraction φ ε w z + initialSlopeContraction φ ε z w =
      initialSlopeContraction φ ε w w + initialSlopeContraction φ ε z z :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.initialSlope_contraction_provider φ ε w z
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
