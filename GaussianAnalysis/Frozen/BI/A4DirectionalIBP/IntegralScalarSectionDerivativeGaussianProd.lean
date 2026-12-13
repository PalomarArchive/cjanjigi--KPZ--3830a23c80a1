-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.IntegrationByParts.Directional

@[expose] public section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped Topology

namespace GaussianAnalysis

theorem integral_scalarSectionDerivative_gaussian_prod {R : Type*}
    [MeasurableSpace R] (μ : Measure R) [IsProbabilityMeasure μ]
    (q : ℝ × R → ℝ) (hq : Measurable q)
    (hC1 : HasAEC1ScalarSections μ q)
    (hprod : Integrable (fun z : ℝ × R => z.1 * q z)
      ((gaussianReal 0 1).prod μ))
    (hderiv : Integrable (scalarSectionDerivative q) ((gaussianReal 0 1).prod μ)) :
    Integrable (fun z : ℝ × R => z.1 * q z) ((gaussianReal 0 1).prod μ) ∧
    Integrable (scalarSectionDerivative q) ((gaussianReal 0 1).prod μ) ∧
    (∫ z, z.1 * q z ∂(gaussianReal 0 1).prod μ) =
      ∫ z, scalarSectionDerivative q z ∂(gaussianReal 0 1).prod μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.integral_scalarSectionDerivative_gaussian_prod_provider μ q hq hC1 hprod hderiv
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
