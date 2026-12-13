-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Characterization.Stein

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace GaussianAnalysis

theorem is_bounded_c1_sin_mul (a : ℝ) :
    is_bounded_c1 (fun x => Real.sin (a * x)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.is_bounded_c1_sin_mul_provider a
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
