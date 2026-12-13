-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.IntegrationByParts.Directional

@[expose] public section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped Topology

namespace GaussianAnalysis

theorem integral_cutoff_deriv_gaussianReal_standard
    (q χ : ℝ → ℝ) (hq : ContDiff ℝ 1 q) (hχ : ContDiff ℝ 1 χ)
    (hχsupport : HasCompactSupport χ) :
    Integrable (fun x => x * (χ x * q x)) (gaussianReal 0 1) ∧
    Integrable (fun x => χ x * deriv q x) (gaussianReal 0 1) ∧
    Integrable (fun x => deriv χ x * q x) (gaussianReal 0 1) ∧
    (∫ x, x * (χ x * q x) ∂gaussianReal 0 1) =
      (∫ x, χ x * deriv q x ∂gaussianReal 0 1) +
      ∫ x, deriv χ x * q x ∂gaussianReal 0 1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.integral_cutoff_deriv_gaussianReal_standard_provider q χ hq hχ hχsupport
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
