module

public import KPZErgodicity.Frozen.AppendixD.FullSupportTopology
public import KPZErgodicity.Frozen.AppendixD.Radon

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- The topology on `radon` in `sec:quotient`, with the cemetery isolated. -/
@[instance_reducible]
noncomputable def radonTopology : TopologicalSpace Radon :=
  TopologicalSpace.coinduced Sum.inl fullSupportTopology ⊔
    TopologicalSpace.coinduced Sum.inr (inferInstance : TopologicalSpace Unit)

end KPZErgodicity.AppendixD

end
