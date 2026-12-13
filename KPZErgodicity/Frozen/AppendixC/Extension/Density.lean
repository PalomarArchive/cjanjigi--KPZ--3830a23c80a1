module

public import KPZErgodicity.Frozen.AppendixC.Extension.InstBorelSpaceState

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `NEind`: the measure represented by a positive admissible density. -/
noncomputable def density (f : Profile) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (f.1 x))

end KPZErgodicity.AppendixCExtension

end
