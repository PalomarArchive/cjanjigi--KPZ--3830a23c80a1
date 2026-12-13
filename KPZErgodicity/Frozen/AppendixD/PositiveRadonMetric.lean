-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixD.VagueTopology
public import KPZErgodicity.Frozen.AppendixD.DPositiveRadon

import KPZErgodicity.AppendixD.Provider.PositiveRadonMetric

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- `sec:quotient`: the ambient formula is a metric bounded by one and induces the
vague topology. Its test integrals are certified in `testIntegral`. -/
theorem positive_radon_metric (φ : QuotientTestFamily) :
    (∀ μ ν : PositiveRadonMeasure, dPositiveRadon φ μ ν ≤ 1) ∧
    ∃ M : MetricSpace PositiveRadonMeasure,
      (∀ μ ν, @dist _ M.toDist μ ν = dPositiveRadon φ μ ν) ∧
      M.toUniformSpace.toTopologicalSpace = vagueTopology :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixD.positive_radon_metric_provider φ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.AppendixD

end
-- FROZEN_ANCHOR_SUFFIX_END
