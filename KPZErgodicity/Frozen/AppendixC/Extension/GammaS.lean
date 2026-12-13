module

public import KPZErgodicity.Frozen.AppendixC.Extension.US
public import KPZErgodicity.Frozen.AppendixC.Extension.RS

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `sec:unique`: Γ_S, with compact-open topologies and their Borel structures. -/
abbrev GammaS (S : ℝ) := C(US S, ℝ) × C(RS S, ℝ)

end KPZErgodicity.AppendixCExtension

end
