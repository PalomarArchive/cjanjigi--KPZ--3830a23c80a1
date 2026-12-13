-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixD.FullSupportTopology
public import KPZErgodicity.Frozen.AppendixD.DFullSupport

import KPZErgodicity.AppendixD.Provider.LemSubspace

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- `lem:subspace`: the full-support formula is bounded by one, complete and
separable, and gives exactly the vague subspace topology. -/
theorem full_support_complete_separable_metric (φ : QuotientTestFamily) :
    (∀ μ ν : FullSupportMeasure, dFullSupport φ μ ν ≤ 1) ∧
    ∃ M : MetricSpace FullSupportMeasure,
      (∀ μ ν, @dist _ M.toDist μ ν = dFullSupport φ μ ν) ∧
      @CompleteSpace _ M.toUniformSpace ∧
      @SeparableSpace _ M.toUniformSpace.toTopologicalSpace ∧
      M.toUniformSpace.toTopologicalSpace = fullSupportTopology :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixD.full_support_complete_separable_metric_provider φ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.AppendixD

end
-- FROZEN_ANCHOR_SUFFIX_END
