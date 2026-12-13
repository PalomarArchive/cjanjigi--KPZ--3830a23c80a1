-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Mollifier.Real

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Convolution Topology ENNReal ContDiff

namespace GaussianAnalysis.RealMollifier

theorem rescale_properties (φ : RealMollifier) (ε : {a : ℝ // 0 < a}) :
    ContDiff ℝ ∞ (φ.rescale ε) ∧
    Function.Even (φ.rescale ε) ∧
    (∀ x, 0 ≤ φ.rescale ε x) ∧
    tsupport (φ.rescale ε) ⊆
      Icc (-(φ.radius * (ε : ℝ))) (φ.radius * (ε : ℝ)) ∧
    Integrable (φ.rescale ε) ∧
    (∫ x, φ.rescale ε x) = 1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.RealMollifier.rescale_properties_provider φ ε
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.RealMollifier

end
-- FROZEN_ANCHOR_SUFFIX_END
