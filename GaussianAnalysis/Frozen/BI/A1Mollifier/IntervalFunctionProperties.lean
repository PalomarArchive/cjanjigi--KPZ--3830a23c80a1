-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Mollifier.Real

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Convolution Topology ENNReal ContDiff

namespace GaussianAnalysis.RealMollifier

theorem intervalFunction_properties (φ : RealMollifier) (ε : {a : ℝ // 0 < a}) (y : ℝ) :
    ContDiff ℝ ∞ (φ.intervalFunction ε y) ∧
    tsupport (φ.intervalFunction ε y) ⊆
      Icc (min 0 y - φ.radius * (ε : ℝ))
        (max 0 y + φ.radius * (ε : ℝ)) ∧
    (∀ x, IntervalIntegrable (fun a => φ.rescale ε (x - a)) volume 0 y ∧
      φ.intervalFunction ε y x =
        ∫ a in 0..y, φ.rescale ε (x - a)) ∧
    ∀ x, HasDerivAt (φ.intervalFunction ε y)
      (φ.rescale ε x - φ.rescale ε (x - y)) x :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.RealMollifier.intervalFunction_properties_provider φ ε y
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.RealMollifier

end
-- FROZEN_ANCHOR_SUFFIX_END
