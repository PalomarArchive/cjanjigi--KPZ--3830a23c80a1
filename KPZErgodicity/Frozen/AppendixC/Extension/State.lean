module

public import KPZErgodicity.Frozen.AppendixC.Extension.InstBorelSpaceProfile

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `sec:unique`: CICP represented by the normalized slice f(0) = 1 of CICM. -/
abbrev State := {f : Profile // f.1 0 = 1}

end KPZErgodicity.AppendixCExtension

end
