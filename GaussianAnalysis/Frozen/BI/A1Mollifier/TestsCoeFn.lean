-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Mollifier.Real

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Convolution Topology ENNReal ContDiff

namespace GaussianAnalysis.RealMollifier

theorem tests_coeFn (φ : RealMollifier) (ε : {a : ℝ // 0 < a}) (y : ℝ) :
    (φ.slopeTest ε y : ℝ → ℝ) =ᵐ[volume]
      (fun v => φ.rescale ε (y - v)) ∧
    (φ.intervalTest ε y : ℝ → ℝ) =ᵐ[volume]
      φ.intervalFunction ε y :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.RealMollifier.tests_coeFn_provider φ ε y
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.RealMollifier

end
-- FROZEN_ANCHOR_SUFFIX_END
