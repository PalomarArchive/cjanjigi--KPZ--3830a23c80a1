module

public import KPZErgodicity.Frozen.AppendixC.Extension.Theta

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `pr:bfP3`: invariance under every real time translation. -/
def is_shift_invariant (Q : Measure Gamma) : Prop := ∀ u : ℝ, Measure.map (theta u) Q = Q

end KPZErgodicity.AppendixCExtension

end
