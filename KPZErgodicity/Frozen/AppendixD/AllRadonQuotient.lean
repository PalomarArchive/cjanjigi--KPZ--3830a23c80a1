module

public import KPZErgodicity.Frozen.AppendixD.PositiveRadonMeasure
public import KPZErgodicity.Frozen.AppendixD.MeasureScalingSetoid

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- The quotient of all positive Radon measures considered in the zero-class remark. -/
abbrev AllRadonQuotient := Quotient (measureScalingSetoid.comap
  (fun μ : PositiveRadonMeasure => μ.1))

end KPZErgodicity.AppendixD

end
