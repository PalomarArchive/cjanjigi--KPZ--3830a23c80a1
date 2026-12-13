module

public import KPZErgodicity.Frozen.AppendixD.FullSupportMeasure
public import KPZErgodicity.Frozen.AppendixD.VagueTopology

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- The vague subspace topology on `M_{>0}` in `lem:subspace`. -/
@[instance_reducible]
noncomputable def fullSupportTopology : TopologicalSpace FullSupportMeasure :=
  TopologicalSpace.induced Subtype.val vagueTopology

end KPZErgodicity.AppendixD

end
