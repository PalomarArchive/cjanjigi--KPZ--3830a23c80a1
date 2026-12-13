module

public import KPZErgodicity.Frozen.AppendixD.AllRadonQuotient

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- The projection of all positive Radon measures in the zero-class remark. -/
def allQuotientProjection : PositiveRadonMeasure → AllRadonQuotient := Quotient.mk _

end KPZErgodicity.AppendixD

end
