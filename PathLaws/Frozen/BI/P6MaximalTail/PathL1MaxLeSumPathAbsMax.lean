-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.MaximalTail

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace PathLaws

theorem pathL1Max_le_sum_pathAbsMax
    {ι : Type*} [Fintype ι]
    (T : ℝ≥0) (x : ι → ℝ)
    (w : ι → C(ℝ≥0, ℝ)) :
    pathL1Max T x w ≤
      (∑ i, |x i|) + ∑ i, pathAbsMax T (w i) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.pathL1Max_le_sum_pathAbsMax_provider T x w
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
