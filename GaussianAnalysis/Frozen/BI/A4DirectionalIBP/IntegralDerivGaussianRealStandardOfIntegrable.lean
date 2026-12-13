-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.IntegrationByParts.Directional

@[expose] public section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped Topology

namespace GaussianAnalysis

theorem integral_deriv_gaussianReal_standard_of_integrable
    (q : ℝ → ℝ) (hq : ContDiff ℝ 1 q)
    (hprod : Integrable (fun x => x * q x) (gaussianReal 0 1))
    (hderiv : Integrable (deriv q) (gaussianReal 0 1)) :
    Integrable (fun x => x * q x) (gaussianReal 0 1) ∧
    Integrable (deriv q) (gaussianReal 0 1) ∧
    (∫ x, x * q x ∂gaussianReal 0 1) =
      ∫ x, deriv q x ∂gaussianReal 0 1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.integral_deriv_gaussianReal_standard_of_integrable_provider q hq hprod hderiv
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
