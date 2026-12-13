-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.MaximalTail

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace PathLaws

theorem pathL1Max_le_iff
    {ι : Type*} [Fintype ι]
    (T : ℝ≥0) (x : ι → ℝ)
    (w : ι → C(ℝ≥0, ℝ)) (a : ℝ) :
    pathL1Max T x w ≤ a ↔
      ∀ u : ℝ≥0, u ≤ T → ∑ i, |x i + w i u| ≤ a :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.pathL1Max_le_iff_provider T x w a
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
