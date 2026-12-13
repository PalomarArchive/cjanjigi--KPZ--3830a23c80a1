-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.MaximalTail

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace PathLaws

theorem pathAbsMax_le_iff
    (T : ℝ≥0) (w : C(ℝ≥0, ℝ)) (a : ℝ) :
    pathAbsMax T w ≤ a ↔
      ∀ u : ℝ≥0, u ≤ T → |w u| ≤ a :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.pathAbsMax_le_iff_provider T w a
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
