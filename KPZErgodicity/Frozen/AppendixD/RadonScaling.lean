module

public import KPZErgodicity.Frozen.AppendixD.Radon
public import KPZErgodicity.Frozen.AppendixD.MeasureScalingSetoid

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- `ζ ∼ η` on `radon` in `sec:quotient`; the cemetery has a singleton class. -/
def radonScaling : Radon → Radon → Prop
  | Sum.inl μ, Sum.inl ν => measureScalingSetoid.r μ.1.1 ν.1.1
  | Sum.inr _, Sum.inr _ => True
  | Sum.inl _, Sum.inr _ => False
  | Sum.inr _, Sum.inl _ => False

end KPZErgodicity.AppendixD

end
