module

public import KPZErgodicity.Frozen.AppendixD.PositiveRadonMeasure

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- The zero Radon measure in the zero-class remark of `sec:quotient`. -/
def zeroRadon : PositiveRadonMeasure := ⟨0, inferInstance⟩

end KPZErgodicity.AppendixD

end
