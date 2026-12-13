module

public import KPZErgodicity.Frozen.AppendixD.RadonScalingSetoid

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- `Radon` in `lem:quotient`: scaling classes of full-support measures and the cemetery. -/
abbrev RadonQuotient := Quotient radonScalingSetoid

end KPZErgodicity.AppendixD

end
