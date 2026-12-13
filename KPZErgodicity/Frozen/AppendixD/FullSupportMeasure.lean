module

public import KPZErgodicity.Frozen.AppendixD.PositiveRadonMeasure

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- `M_{>0}` in `sec:quotient`: the Radon measures whose support is all of `ℝ`. -/
abbrev FullSupportMeasure := {μ : PositiveRadonMeasure // μ.1.support = Set.univ}

end KPZErgodicity.AppendixD

end
