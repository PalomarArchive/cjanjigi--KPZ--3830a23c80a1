module

public import KPZErgodicity.Frozen.AppendixD.Radon

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- The state `∂` adjoined to `M_{>0}` in `sec:quotient`. -/
def cemetery : Radon := Sum.inr ()

end KPZErgodicity.AppendixD

end
