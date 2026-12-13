module

public import KPZErgodicity.Frozen.AppendixC.Extension.Profile
public import GreensCDRP.Frozen.Assumptions.CICMTopology

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable instance instTopologicalSpaceProfile : TopologicalSpace Profile := GreensCDRP.cicmTopology

end KPZErgodicity.AppendixCExtension

end
