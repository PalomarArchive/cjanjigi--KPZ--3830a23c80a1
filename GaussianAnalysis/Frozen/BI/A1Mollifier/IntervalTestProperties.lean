-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Mollifier.Real

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Convolution Topology ENNReal ContDiff

namespace GaussianAnalysis.RealMollifier

theorem intervalTest_properties (φ : RealMollifier) (ε : {a : ℝ // 0 < a}) :
    ContDiff ℝ ∞ (φ.intervalTest ε) ∧
    (∀ y, HasDerivAt (φ.intervalTest ε) (φ.slopeTest ε y) y) ∧
    (∀ y, ‖φ.intervalTest ε y‖ ^ 2 ≤ |y|) ∧
    ∀ y, ‖φ.slopeTest ε y‖ ^ 2 = φ.covariance ε 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.RealMollifier.intervalTest_properties_provider φ ε
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.RealMollifier

end
-- FROZEN_ANCHOR_SUFFIX_END
