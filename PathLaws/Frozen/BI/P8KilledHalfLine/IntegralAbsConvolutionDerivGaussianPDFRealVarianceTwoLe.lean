-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.KilledHalfLine

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Convolution

theorem integral_abs_convolution_deriv_gaussianPDFReal_varianceTwo_le
    (R : ℝ → ℝ) (hR : Integrable R volume)
    (hRnonneg : ∀ᵐ z ∂(volume : Measure ℝ), 0 ≤ R z)
    (hRmass : (∫ z : ℝ, R z) = 1) (d : ℝ) :
    (∀ v : ℝ, 0 < v →
      Integrable (fun z : ℝ =>
        R z * deriv (gaussianPDFReal 0 (2 * v.toNNReal)) (d - z)) volume) ∧
      IntegrableOn
        (fun v : ℝ =>
          |(R ⋆ deriv (gaussianPDFReal 0 (2 * v.toNNReal))) d|)
        (Ioi 0) volume ∧
      (∫ v : ℝ in Ioi 0,
        |(R ⋆ deriv (gaussianPDFReal 0 (2 * v.toNNReal))) d|) ≤
        (1 / 2 : ℝ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.integral_abs_convolution_deriv_gaussianPDFReal_varianceTwo_le_provider R hR hRnonneg hRmass d
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
