module

public import KPZErgodicity.Frozen.AppendixC.Extension.InstBorelSpaceState

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `subsec:ergodic`: the two-sided state-path shift with product σ-algebra. -/
def stateShift (u : ℝ) (x : ℝ → State) : ℝ → State := fun t => x (t + u)

end KPZErgodicity.AppendixCExtension

end
