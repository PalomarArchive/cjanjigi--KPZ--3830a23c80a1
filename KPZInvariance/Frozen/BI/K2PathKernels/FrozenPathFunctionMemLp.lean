-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Mollified.PathKernelsBase

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem frozenPathFunction_memLp (s : ℝ) (T : ℝ≥0) (f : ℝ → ℝ)
    (hf : Continuous f) (hc : HasCompactSupport f)
    (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    MemLp (frozenPathFunction s T f X) 2 volume :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.frozenPathFunction_memLp_provider s T f hf hc X
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
