-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.KilledHalfLine

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Convolution

theorem halfLineGreenKernel_nonneg_le (a b : ℝ≥0) :
    0 ≤ halfLineGreenKernel a b ∧ halfLineGreenKernel a b ≤ b :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.halfLineGreenKernel_nonneg_le_provider a b
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
