-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixD.AllRadonQuotientTopology
public import KPZErgodicity.Frozen.AppendixD.ZeroRadon

import KPZErgodicity.AppendixD.Provider.ZeroClassNeighborhood

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- The zero-class remark in `sec:quotient`: every neighborhood of the zero class
in the quotient of all positive Radon measures is the entire quotient. -/
theorem zero_class_neighborhood (U : Set AllRadonQuotient)
    (hU : U ∈ @nhds AllRadonQuotient allRadonQuotientTopology
      (allQuotientProjection zeroRadon)) : U = Set.univ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixD.zero_class_neighborhood_provider U hU
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.AppendixD

end
-- FROZEN_ANCHOR_SUFFIX_END
