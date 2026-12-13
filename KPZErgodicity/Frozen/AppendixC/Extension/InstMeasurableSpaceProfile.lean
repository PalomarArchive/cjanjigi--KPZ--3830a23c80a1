module

public import KPZErgodicity.Frozen.AppendixC.Extension.InstTopologicalSpaceProfile

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable instance instMeasurableSpaceProfile : MeasurableSpace Profile := borel Profile

end KPZErgodicity.AppendixCExtension

end
