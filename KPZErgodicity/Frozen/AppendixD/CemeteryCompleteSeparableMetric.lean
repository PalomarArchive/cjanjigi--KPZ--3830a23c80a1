-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixD.RadonTopology
public import KPZErgodicity.Frozen.AppendixD.DRadonCemetery

import KPZErgodicity.AppendixD.Provider.CemeteryCompleteSeparableMetric

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- `sec:quotient`: adjoining the isolated cemetery with the stated distance
preserves completeness and separability. -/
theorem cemetery_complete_separable_metric (φ : QuotientTestFamily) :
    ∃ M : MetricSpace Radon,
      (∀ x y, @dist _ M.toDist x y = dRadonCemetery φ x y) ∧
      @CompleteSpace _ M.toUniformSpace ∧
      @SeparableSpace _ M.toUniformSpace.toTopologicalSpace ∧
      M.toUniformSpace.toTopologicalSpace = radonTopology :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixD.cemetery_complete_separable_metric_provider φ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.AppendixD

end
-- FROZEN_ANCHOR_SUFFIX_END
