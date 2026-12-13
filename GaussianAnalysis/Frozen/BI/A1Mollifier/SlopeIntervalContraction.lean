-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Mollifier.Real

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Convolution Topology ENNReal ContDiff

namespace GaussianAnalysis.RealMollifier

theorem slope_interval_contraction (φ : RealMollifier) (ε : {a : ℝ // 0 < a}) (w z : ℝ) :
    IntervalIntegrable (fun a => φ.covariance ε (w - a)) volume 0 z ∧
    inner ℝ (φ.slopeTest ε w) (φ.intervalTest ε z) =
      (∫ a in 0..z, φ.covariance ε (w - a)) ∧
    inner ℝ (φ.slopeTest ε w) (φ.intervalTest ε z) =
      φ.covariancePrimitive ε w + φ.covariancePrimitive ε (z - w) ∧
    |inner ℝ (φ.slopeTest ε w) (φ.intervalTest ε z)| ≤ 1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.RealMollifier.slope_interval_contraction_provider φ ε w z
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.RealMollifier

end
-- FROZEN_ANCHOR_SUFFIX_END
