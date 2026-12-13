module

public import KPZErgodicity.Frozen.AppendixC.Extension.InstMeasurableSpaceState

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

instance instBorelSpaceState : BorelSpace State := ⟨rfl⟩

end KPZErgodicity.AppendixCExtension

end
