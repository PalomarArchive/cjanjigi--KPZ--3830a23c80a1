-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.KilledHalfLineAux

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

theorem integral_abs_deriv_gaussianPDFReal_varianceTwo (d : ℝ) :
    IntegrableOn
        (fun v : ℝ => |deriv (gaussianPDFReal 0 (2 * v.toNNReal)) d|)
        (Ioi 0) volume ∧
      (∫ v : ℝ in Ioi 0,
        |deriv (gaussianPDFReal 0 (2 * v.toNNReal)) d|) =
        if d = 0 then 0 else (1 / 2 : ℝ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.integral_abs_deriv_gaussianPDFReal_varianceTwo_provider d
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
