-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import PathLaws.Frozen.KH.GammaIntegerShapeLimit.IntegerShapeCdf
import PathLaws.KH.Provider.GammaIntegerShapeLimit.IntegerShapeCdfTendstoUniformlyOn

@[expose] public section

open Filter ProbabilityTheory
open scoped Topology

namespace PathLaws.Gamma

theorem integerShapeCdf_tendstoUniformlyOn (K : Set ℝ) (hK : IsCompact K) :
    TendstoUniformlyOn integerShapeCdf
      (fun z : ℝ => cdf (gaussianReal 0 1) (Real.sqrt 2 * z)) atTop K :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Gamma.integerShapeCdf_tendstoUniformlyOn_provider K hK
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Gamma

end
-- FROZEN_ANCHOR_SUFFIX_END
