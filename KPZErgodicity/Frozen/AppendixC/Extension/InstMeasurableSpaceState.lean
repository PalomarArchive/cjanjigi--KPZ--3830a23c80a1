module

public import KPZErgodicity.Frozen.AppendixC.Extension.State

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable instance instMeasurableSpaceState : MeasurableSpace State := borel State

end KPZErgodicity.AppendixCExtension

end
