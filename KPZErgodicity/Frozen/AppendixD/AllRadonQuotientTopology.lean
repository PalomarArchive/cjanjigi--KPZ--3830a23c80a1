module

public import KPZErgodicity.Frozen.AppendixD.VagueTopology
public import KPZErgodicity.Frozen.AppendixD.AllQuotientProjection

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- The quotient topology in the zero-class remark of `sec:quotient`. -/
@[instance_reducible]
noncomputable def allRadonQuotientTopology : TopologicalSpace AllRadonQuotient :=
  TopologicalSpace.coinduced allQuotientProjection vagueTopology

end KPZErgodicity.AppendixD

end
