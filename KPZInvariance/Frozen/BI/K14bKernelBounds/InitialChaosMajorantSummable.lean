-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Chaos.KernelBoundsAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

universe u v

namespace KPZInvariance

theorem initialChaosMajorant_summable (T : {a : ℝ // 0 < a}) :
    initialChaosMajorant T 0 = 1 ∧
    (∀ n, 0 ≤ initialChaosMajorant T n) ∧
    Summable (initialChaosMajorant T) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.initialChaosMajorant_summable_provider T
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
