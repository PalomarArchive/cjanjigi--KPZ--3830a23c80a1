-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Mollifier.RealAux

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Convolution Topology ENNReal ContDiff

namespace GaussianAnalysis

theorem orientedIntervalTest_properties (y z : ℝ) :
    (orientedIntervalTest y : ℝ → ℝ) =ᵐ[volume] orientedInterval y ∧
    ‖orientedIntervalTest y‖ ^ 2 = |y| ∧
    inner ℝ (orientedIntervalTest y) (orientedIntervalTest z) =
      (|y| + |z| - |y - z|) / 2 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.orientedIntervalTest_properties_provider y z
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
