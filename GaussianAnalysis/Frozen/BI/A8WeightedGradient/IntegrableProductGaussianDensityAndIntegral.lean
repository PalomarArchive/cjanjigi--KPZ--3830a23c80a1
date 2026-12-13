-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.HeatKernel.WeightedGradient
public import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace GaussianAnalysis

theorem integrable_productGaussianDensity_and_integral
    (n : ℕ) (v : ℝ) (hv : 0 < v) :
    Integrable (productGaussianDensity (n := n) v hv) ∧
      (∫ z : Fin n → ℝ, productGaussianDensity v hv z) = 1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.integrable_productGaussianDensity_and_integral_provider n v hv
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
