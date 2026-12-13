-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.HeatKernel.WeightedGradient
public import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace GaussianAnalysis

theorem hasDerivAt_productGaussianDensity_update {n : ℕ}
    (v : ℝ) (hv : 0 < v) (i : Fin n) (z : Fin n → ℝ) :
    HasDerivAt
      (fun a : ℝ =>
        productGaussianDensity v hv (Function.update z i a))
      (productGaussianDensityDeriv v hv i z) (z i) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.hasDerivAt_productGaussianDensity_update_provider v hv i z
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
