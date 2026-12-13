-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.KilledHalfLine

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Convolution

theorem integral_gaussianPDFReal_sub_reflection
    (a b : ℝ≥0) :
    IntegrableOn
        (fun v : ℝ =>
          gaussianPDFReal 0 (2 * v.toNNReal) ((b : ℝ) - a) -
            gaussianPDFReal 0 (2 * v.toNNReal) ((b : ℝ) + a))
        (Ioi 0) volume ∧
      (∫ v : ℝ in Ioi 0,
        gaussianPDFReal 0 (2 * v.toNNReal) ((b : ℝ) - a) -
          gaussianPDFReal 0 (2 * v.toNNReal) ((b : ℝ) + a)) =
        halfLineGreenKernel a b :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.integral_gaussianPDFReal_sub_reflection_provider a b
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
