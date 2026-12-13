module

public import KPZErgodicity.Frozen.AppendixC.Extension.InstMeasurableSpaceProfile

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

instance instBorelSpaceProfile : BorelSpace Profile := ⟨rfl⟩

end KPZErgodicity.AppendixCExtension

end
