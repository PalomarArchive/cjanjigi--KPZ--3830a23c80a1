module

public import KPZErgodicity.Frozen.AppendixC.Extension.IsRegularSample

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `app:extend`: samples on the derived full-measure domain of physical paths. -/
abbrev Sample {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) := {ω : Ω // IsRegularSample M ω}

end KPZErgodicity.AppendixCExtension

end
