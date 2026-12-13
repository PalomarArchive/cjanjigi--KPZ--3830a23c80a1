module

public import KPZErgodicity.Frozen.AppendixD.FullSupportMeasure

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- `radon` in `sec:quotient`: full-support measures with one cemetery state. -/
abbrev Radon := FullSupportMeasure ⊕ Unit

end KPZErgodicity.AppendixD

end
