-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Mollifier.Real

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Convolution Topology ENNReal ContDiff

namespace GaussianAnalysis.RealMollifier

theorem slope_contraction (φ : RealMollifier) (ε : {a : ℝ // 0 < a}) (w z : ℝ) :
    Integrable (fun v => φ.rescale ε (w - v) * φ.rescale ε (z - v)) ∧
    (∫ v, φ.rescale ε (w - v) * φ.rescale ε (z - v)) =
      φ.covariance ε (z - w) ∧
    inner ℝ (φ.slopeTest ε w) (φ.slopeTest ε z) =
      φ.covariance ε (z - w) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.RealMollifier.slope_contraction_provider φ ε w z
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.RealMollifier

end
-- FROZEN_ANCHOR_SUFFIX_END
