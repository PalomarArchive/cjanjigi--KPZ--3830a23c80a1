-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.TwoSided

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws

theorem continuous_reanchorPath (a : ℝ) :
    Continuous (reanchorPath a) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.continuous_reanchorPath_provider a
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
