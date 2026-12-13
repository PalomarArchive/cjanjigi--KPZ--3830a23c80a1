module

public import KPZErgodicity.Frozen.AppendixD.RadonQuotient

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- The projection `p(ζ) = [ζ]` in `lem:quotient`. -/
def quotientProjection : Radon → RadonQuotient := Quotient.mk radonScalingSetoid

end KPZErgodicity.AppendixD

end
