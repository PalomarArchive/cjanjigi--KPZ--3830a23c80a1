-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.KilledHalfLineAux

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

theorem hasDerivAt_gaussianPDFReal_varianceTwo
    (v : Ioi (0 : ℝ)) (d : ℝ) :
    HasDerivAt (gaussianPDFReal 0 (2 * v.1.toNNReal))
      (-d / (2 * v.1) * gaussianPDFReal 0 (2 * v.1.toNNReal) d) d :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.hasDerivAt_gaussianPDFReal_varianceTwo_provider v d
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
