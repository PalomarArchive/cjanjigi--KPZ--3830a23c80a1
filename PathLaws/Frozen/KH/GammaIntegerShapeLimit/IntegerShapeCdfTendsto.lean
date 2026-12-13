-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import PathLaws.Frozen.KH.GammaIntegerShapeLimit.IntegerShapeCdf
import PathLaws.KH.Provider.GammaIntegerShapeLimit.IntegerShapeCdfTendsto

@[expose] public section

open Filter ProbabilityTheory
open scoped Topology

namespace PathLaws.Gamma

theorem integerShapeCdf_tendsto (a : ℕ → ℕ) (z : ℕ → ℝ) (z₀ : ℝ)
    (ha : Tendsto a atTop atTop) (hz : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun n : ℕ => integerShapeCdf (a n) (z n)) atTop
      (𝓝 (cdf (gaussianReal 0 1) (Real.sqrt 2 * z₀))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Gamma.integerShapeCdf_tendsto_provider a z z₀ ha hz
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Gamma

end
-- FROZEN_ANCHOR_SUFFIX_END
