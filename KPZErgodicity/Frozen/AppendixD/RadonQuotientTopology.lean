module

public import KPZErgodicity.Frozen.AppendixD.RadonTopology
public import KPZErgodicity.Frozen.AppendixD.QuotientProjection

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- The quotient topology of `Radon` in `lem:quotient`. -/
@[instance_reducible]
noncomputable def radonQuotientTopology : TopologicalSpace RadonQuotient :=
  TopologicalSpace.coinduced quotientProjection radonTopology

end KPZErgodicity.AppendixD

end
